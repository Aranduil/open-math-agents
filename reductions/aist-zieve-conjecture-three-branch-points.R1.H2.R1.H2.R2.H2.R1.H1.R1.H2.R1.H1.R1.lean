import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Genus-1 r3(a) = 1, 2 in b or 2 in c: Unconditional k = 2 (r2(a) = 3) Closure & Binary s Split
-- Credit: @pokemonlover1234
--
-- Proves 100% of the handle-absorption boundary k = 2 (a.count 2 = 2, r2(a) = 3) for all d >= 9
-- via 4-dart genus-raising add_22_handle (22 and same-y) on universal_multiTree_twoEdges / Has2StarY,
-- plus genus-preserving gluing atoms M31, M32, M7b, M10, and E1 pairs on lifted HasTwoEdges.
-- Splits residual excess-2-cycle cases (3 <= a.count 2) along binary-terminal 1 in a vs 1 notin a.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (card_add card_cons card_eq_one card_eq_zero card_erase_of_mem card_pos card_replicate card_singleton cons_add cons_erase cons_swap count_add count_cons_of_ne count_eq_zero count_filter count_pos count_replicate count_replicate_self exists_cons_of_mem exists_mem_of_ne_zero filter_cons_of_pos gcd_dvd induction_on le_sum_of_mem mem_add mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_mem_erase mem_replicate pair_comm replicate_add replicate_succ replicate_zero singleton_add sum_add sum_cons sum_replicate)
open Finset (card_bij card_image_of_injective card_product card_univ eq_of_subset_of_card_le mem_filter mem_image mem_insert mem_singleton mem_union mem_univ)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private noncomputable def _C {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_C p a).card

private lemma _k {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _C p a↔p.SameCycle a x:=by
 classical
 simp [_C]

private lemma _aV {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _C p a :=
 _k.mpr (SameCycle.refl p a)

private lemma _c2 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_C p a=_C p b:=by
 ext x
 simp only [_k];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _bD {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_C p a) (_C p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_k.mp ha).trans (_k.mp hb).symm)

private lemma _au {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_C p a={a}:=by
 ext x
 simp only [_k,mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _aK {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_C p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_k,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _cw {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_aV p a⟩

private lemma _u {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _aK hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_au h]

private lemma _ax {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_aK h]

private lemma _b {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_c2 h]

private lemma _bK {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_C p⁻¹ a=_C p a:=by
   ext x
   simp only [_k]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _aO {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _w {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _U {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _Z {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _aa {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _p {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(swap a b * p).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 classical
 let q:Perm α := swap a b * p
 have hstep : ∀ u : α,∀ n : ℕ,(∀ k < n,(p ^ k) u≠ p⁻¹ a∧(p ^ k) u≠ p⁻¹ b) →
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero => intro _;rfl
   | succ n ih =>
     intro hr;have ihn:(q ^ n) u=(p ^ n) u:=ih (fun k hk => hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ihn]
     have hna:p ((p ^ n) u)≠ a:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_U p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_U p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       exact _Z h1
   exact _Z (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_w p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       exact (_Z h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _Z (by rw [hstep b n hr,hn])
 have hclosed : ∀ u,(p.SameCycle a u∨p.SameCycle b u) →
     (p.SameCycle a (q u)∨p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))∨p.SameCycle b (swap a b (p u))
   by_cases h1:p u=a
   · rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   · by_cases h2:p u=b
     · rw [h2,swap_apply_right];exact Or.inl (SameCycle.refl p a)
     · rw [swap_apply_of_ne_of_ne h1 h2];rcases hu with ha | hb
       · exact Or.inl (sameCycle_apply_right.mpr ha)
       · exact Or.inr (sameCycle_apply_right.mpr hb)
 have hpow : ∀ n : ℕ,p.SameCycle a ((q ^ n) a)∨p.SameCycle b ((q ^ n) a):=by
   intro n
   induction n with
   | zero => exact Or.inl (SameCycle.refl p a)
   | succ n ih => rw [pow_succ',Perm.mul_apply];exact hclosed _ ih
 intro x;constructor
 · intro hx;obtain ⟨n,hn⟩:=hx.exists_nat_pow_eq;rw [← hn];exact hpow n
 · intro hx;rcases hx with ha | hb
   · exact hqa x ha
   · exact hqab.trans (hqb x hb)

private lemma _am {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (swap a b * p).SameCycle x y↔p.SameCycle x y:=by
 have hfix : ∀ z,p.SameCycle x z→ (swap a b * p) z=p z:=by
   intro z hz;change swap a b (p z)=p z;apply swap_apply_of_ne_of_ne
   · intro h;exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
   · intro h;exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
 have hpow : ∀ k : ℕ,((swap a b * p) ^ k) x=(p ^ k) x:=by
   intro k
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_Z rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _Z hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _Z (by rw [hpow n,hn])

private lemma _f {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(p * swap a b).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 intro x
 have hconj:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle a x ↔
     (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_w p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_p p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_p p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _X {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (p * swap a b).SameCycle x y↔p.SameCycle x y:=by
 have hconj:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle x y ↔
     (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_w p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_am p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aq {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_C (swap a b * p) a=_C p a ∪ _C p b:=by
   ext x
   simp only [_k,mem_union];exact _p p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bD hab)]

private lemma _M {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_C (p * swap a b) a=_C p a ∪ _C p b:=by
   ext x
   simp only [_k,mem_union];exact _f p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bD hab)]

private lemma _at {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_C (swap a b * p) x=_C p x:=by
   ext y
   simp only [_k];exact _am p ha hb
 simp [oL,horb]

private lemma _K {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_C (p * swap a b) x=_C p x:=by
   ext y
   simp only [_k];exact _X p ha hb
 simp [oL,horb]

private def _i {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _H {m : ℕ} (p:Perm (Fin m)):_i p 0=0:=rfl

private lemma _A {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _i p i.succ=(p i).succ:=rfl

private lemma _cH {m : ℕ} (p:Perm (Fin m)):(_i p)⁻¹ = _i p⁻¹ := rfl

private lemma _ck {m : ℕ}:_i (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bx {m : ℕ} (p q:Perm (Fin m)):_i (p * q)=_i p * _i q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _cG {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _i (p ^ k)=(_i p) ^ k:=by
 induction k with
 | zero => exact _ck
 | succ k ih => rw [pow_succ,pow_succ,_bx,ih]

private lemma _q {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_i p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _cG,_A] at hk;exact _Z (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _Z (by rw [← _cG,_A,hk])

private lemma _e {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_i p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_H p);exact Fin.succ_ne_zero i this.symm

private lemma _bJ {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_i p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_i p)⁻¹ = _i p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_H]
   · rw [Perm.inv_eq_iff_eq];simp [_A]
 have hpow : ∀ n : ℤ,(_i p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _A,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_A,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _T {m : ℕ} (p:Perm (Fin m)):oL (_i p) 0=1 :=
 (_u (_i p) 0).mpr (_H p)

private lemma _y {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_i p) i.succ=oL p i:=by
 have hbij:_C (_i p) i.succ=(_C p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_k,_e]
   · simp only [_k,mem_image,_q,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,card_image_of_injective _ (Fin.succ_injective m)]

private lemma _cv {m : ℕ} (p:Perm (Fin m)) :
   (_i p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_i p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_H]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_A]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _a2 {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_i p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_i p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_A]
 have hqu:q u.succ=0:=by simp [q,t,_H]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_A]
 have hstep : ∀ i:Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi:i=u
   · rw [hi];refine ⟨(2 : ℕ),?_⟩;rw [zpow_natCast,sq,Perm.mul_apply,hqu,hq0]
   · exact ⟨1,by simp [hqne i hi]⟩
 constructor
 · intro h
   by_contra hne
   have hinv : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q v=0→ p.SameCycle a u)∧(∀ j:Fin m,q v=j.succ→ p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;have hau:p.SameCycle a u:=h0 rfl;rw [hq0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact hau.trans ⟨1,rfl⟩⟩
     · intro _ hs;have hai:p.SameCycle a i:=hs i rfl
       by_cases hi:i=u
       · rw [hi,hqu];exact ⟨fun _ => hi ▸ hai,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · rw [hqne i hi]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨1,rfl⟩⟩
   have hinv_back : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q⁻¹ v=0→ p.SameCycle a u)∧(∀ j:Fin m,q⁻¹ v=j.succ→ p.SameCycle a j):=by
     have hqinv0:q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact hqu.symm
     have hqinvpu:q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact hq0.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;rw [hqinv0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     · intro _ hs;have hai:p.SameCycle a i:=hs i rfl
       by_cases hi:i=p u
       · subst hi;rw [hqinvpu]
         exact ⟨fun _ => hai.trans ⟨-1,by simp⟩,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · have hne':p⁻¹ i≠ u:=fun heq => hi (by rw [← heq];simp)
         have hqinv:q⁻¹ i.succ=(p⁻¹ i).succ:=by
           rw [Perm.inv_eq_iff_eq];rw [hqne (p⁻¹ i) hne'];simp
         rw [hqinv]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have hpred : ∀ n : ℤ,
       ((q ^ n) a.succ=0→ p.SameCycle a u) ∧
       (∀ j:Fin m,(q ^ n) a.succ=j.succ→ p.SameCycle a j):=by
     intro n
     induction n using Int.induction_on with
     | zero =>
       simp only [zpow_zero,Perm.coe_one,id_eq]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [Fin.succ_injective _ hj]⟩
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact hinv _ ih.1 ih.2
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       exact hinv_back _ ih.1 ih.2
   exact hne ((hpred k).2 b hk)
 · rintro ⟨k,hk⟩
   have hpow : ∀ n : ℤ,q.SameCycle a.succ ((p ^ n) a).succ:=by
     intro n
     induction n using Int.induction_on with
     | zero => simpa using SameCycle.refl q a.succ
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact ih.trans (hstep ((p ^ (n : ℤ)) a))
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_w] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _a3 {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _i p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _i p)⁻¹ = _i p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _aa,hinv_eq,_a2,_aa]

private def _d {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _aA {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_d]

private lemma _al {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_d]

private lemma _cc {d₁ d₂ : ℕ} :
   _d (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _bA {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _d (p₁ * q₁) (p₂ * q₂)=_d p₁ p₂ * _d q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _co {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_d p₁ p₂)⁻¹ = _d p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _bA,mul_inv_cancel,mul_inv_cancel,_cc])).symm

private lemma _bu {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_aA,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _co,_aA,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bZ {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_al,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _co,_al,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _O {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bu] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bu p₁ p₂ k a⟩

private lemma _aZ {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bZ] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bZ p₁ p₂ k a⟩

private lemma _l {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_bu] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _Q {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_C (_d p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_C p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_k,mem_image,_O];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_k,mem_image];constructor
     · intro hsc;exact absurd hsc (_l p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _a0 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_C (_d p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_C p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_k,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_l p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_k,mem_image,_aZ];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _bg {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bY {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [Multiset.map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _aD {s:Multiset ℕ} (hs:s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmin⟩
     by_cases ham:a≤ m
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma _b7 {s:Multiset ℕ} (hs:s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma:m≤ a
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _h {s:Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _ap {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _aN {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
   (hb2:2≤ b.card) (hc2:2≤ c.card)
   (hbsum:b.sum=d) (hcsum:c.sum=d) (hle:b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1:b.card * x≤ d:=hbsum ▸ _h hxb;have h2:c.card * x≤ d:=hcsum ▸ _h hxc
 have h3:(b.card+c.card) * x≤ 2 * d:=by rw [Nat.add_mul];omega
 set u:=b.card+c.card;set f:=d+2 - u
 have hu4:4≤ u:=by omega
 have hf1:1≤ f:=by omega
 have hd_eq:d=u+f - 2:=by omega
 by_contra hgt
 have hxf:f+1≤ x:=by omega
 have hmul:u * (f+1)≤ u * x:=Nat.mul_le_mul_left u hxf
 have hbound2:u * (f+1)+4≤ 2 * u+2 * f:=by omega
 zify at hu4 hf1 hbound2
 nlinarith

private lemma _V {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _S {s:Multiset ℕ} {a : ℕ} (h:a ∈ s):s≠ 0:=by
 rintro rfl;simp at h

private lemma _r (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _N (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_r,_r,cons_swap]

private lemma _cu {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _a7 {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _j {m:Multiset ℕ} {v k : ℕ} (hk:k≤ m.count v) :
   ∃ r:Multiset ℕ,m=Multiset.replicate k v+r:=by
 induction k generalizing m with
 | zero => exact ⟨m,by simp⟩
 | succ k ih =>
   have hvm:v ∈ m:=count_pos.mp (by omega)
   have hk':k≤ (m.erase v).count v:=by
     rw [Multiset.count_erase_self];omega
   rcases ih hk' with ⟨r,hr⟩;refine ⟨r,?_⟩;rw [replicate_succ,cons_add,← hr,cons_erase hvm]

private lemma _ao {m:Multiset ℕ}
   (h2:2 ∈ m) {u : ℕ} (hu:u ∈ m) (hodd:Odd u):m.gcd=1:=by
 have hd2:m.gcd ∣ 2:=gcd_dvd h2;have hdu:m.gcd ∣ u:=gcd_dvd hu
 have hle2:m.gcd≤ 2:=Nat.le_of_dvd (by decide) hd2
 have hne0:m.gcd≠ 0:=by
   intro h0;rw [h0] at hd2;exact absurd (zero_dvd_iff.mp hd2) (by decide)
 have hne2:m.gcd≠ 2:=by
   intro h2eq;rw [h2eq] at hdu;rcases hodd with ⟨t,rfl⟩;rcases hdu with ⟨r,hr⟩;omega
 omega

private lemma _g {m:Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k):m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h

private lemma _c7 {m:Multiset ℕ}
   (hpos : ∀ x ∈ m,0 < x) (hle3 : ∀ x ∈ m,x≤ 3) :
   m.card=m.count 1+m.count 2+m.count 3 ∧
   m.sum=m.count 1+2 * m.count 2+3 * m.count 3:=by
 induction m using induction_on with
 | empty => simp
 | cons x s ih =>
   have hxpos:0 < x:=hpos x (mem_cons_self _ _);have hxle:x≤ 3:=hle3 x (mem_cons_self _ _)
   have ⟨hcard,hsum⟩:=ih (fun y hy => hpos y (mem_cons_of_mem hy))
     (fun y hy => hle3 y (mem_cons_of_mem hy))
   have hx123:x=1∨x=2∨x=3:=by omega
   rcases hx123 with rfl | rfl | rfl <;>
     simp <;> omega

private lemma _b2 {m:Multiset ℕ}
   (hpos : ∀ x ∈ m,0 < x) (hle2 : ∀ x ∈ m,x≤ 2) :
   m.card=m.count 1+m.count 2 ∧
   m.sum=m.count 1+2 * m.count 2:=by
 have ⟨hc,hs⟩:=_c7 hpos (fun x hx => le_trans (hle2 x hx) (by omega))
 have hc3:m.count 3=0:=count_eq_zero.mpr (fun h => by have:=hle2 3 h;omega)
 omega

private lemma _bq {m:Multiset ℕ}
   (hge2 : ∀ x ∈ m,2≤ x) (hle4 : ∀ x ∈ m,x≤ 4) :
   m.card=m.count 2+m.count 3+m.count 4 ∧
   m.sum=2 * m.count 2+3 * m.count 3+4 * m.count 4:=by
 induction m using induction_on with
 | empty => simp
 | cons x s ih =>
   have hxge:2≤ x:=hge2 x (mem_cons_self _ _);have hxle:x≤ 4:=hle4 x (mem_cons_self _ _)
   have ⟨hcard,hsum⟩:=ih (fun y hy => hge2 y (mem_cons_of_mem hy))
     (fun y hy => hle4 y (mem_cons_of_mem hy))
   have hx234:x=2∨x=3∨x=4:=by omega
   rcases hx234 with rfl | rfl | rfl <;>
     simp <;> omega

private lemma _bb {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _F {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _x {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
   Transitive x y z ↔ ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),g i=j:=by
 have heq:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({y,z}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · have hx:u=(y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl | rfl <;> simp)
 change (∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),g i=j)↔_;rw [heq]

private lemma _bo {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
   Transitive x y z ↔
     ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y}:Set (Perm (Fin d))),g i=j:=by
 have heq:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({x,y}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];have hz:z=(x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz;rw [hz]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
   · exact Subgroup.closure_mono (by
       intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg ⊢;tauto)
 simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive,heq]

private lemma _aI {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_F,hx],by rw [_F,hz],
   by rw [_F,hy],?_,?_⟩
 · have h1:y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
   have h2:z⁻¹ * y⁻¹ = x:=by
     have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 · intro i j;rcases htr i j with ⟨g,hg,hgj⟩;refine ⟨g,?_,hgj⟩
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   exact hsub hg

private lemma _a1 {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_w p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_w p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_w p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_w p]
 have hdisj_ra:r.Disjoint ca:=by
   intro x
   by_cases hx:p.SameCycle a x
   · exact Or.inl (hr_a x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hdisj_rb:r.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle b x
   · exact Or.inl (hr_b x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hp_eq:p=ca * cb * r:=by
   have h1:ca * cb=cb * ca:=hdisj_ab.commute;have h2:r * ca=ca * r:=hdisj_ra.commute;have h3:r * cb=cb * r:=hdisj_rb.commute;have h4:ca * cb⁻¹ = cb⁻¹ * ca:=hdisj_ab.inv_right.commute
   calc p=p * (ca⁻¹ * ca) * (cb⁻¹ * cb):=by simp
     _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by
       calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
         = p * ca⁻¹ * (ca * cb⁻¹) * cb:=by simp [mul_assoc]
         _=p * ca⁻¹ * (cb⁻¹ * ca) * cb:=by rw [h4]
         _=(p * ca⁻¹ * cb⁻¹) * (ca * cb):=by simp [mul_assoc]
         _=(p * ca⁻¹ * cb⁻¹) * (cb * ca):=by rw [h1]
         _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by simp [mul_assoc]
     _=r * cb * ca:=rfl
     _=cb * r * ca:=by rw [h3]
     _=cb * (r * ca):=by rw [mul_assoc]
     _=cb * (ca * r):=by rw [h2]
     _=(cb * ca) * r:=by rw [← mul_assoc]
     _=(ca * cb) * r:=by rw [h1]
 have horb_q:_C q a=_C p a ∪ _C p b:=by
   ext x
   simp only [_k,mem_union];exact _p p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_p p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _aK hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_bD hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_p p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_p p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_p p hab (p x)).mp h with h1 | h2
       · exact hx.1 (sameCycle_apply_right.mp h1)
       · exact hx.2 (sameCycle_apply_right.mp h2)
     have hqapx:qa (p x)=p x:=cycleOf_apply_of_not_sameCycle hnq
     have hqx:q x=p x:=by
       change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
       · intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
       · intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
     change q x=qa (r x);rw [hrx,hqapx,hqx]
 have hq_ct:q.cycleType={oL p a+oL p b}+r.cycleType:=by
   rw [hq_eq,hdisj_qar.cycleType_mul,hqa_cyc.cycleType,hqa_card]
 have hp_ct:p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by
   have hdisj_abr:(ca * cb).Disjoint r:=hdisj_ra.symm.mul_left hdisj_rb.symm;rw [hp_eq,hdisj_abr.cycleType_mul,hdisj_ab.cycleType_mul]
 have hunit : ∀ u:Fin d,
     (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} ∧
     (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
   intro u
   by_cases hu:p u=u
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_u p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_ax hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_aO q;have hple:=_aO p
 have hfix_cnt:(if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1:q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [hq_ct];simp
   have h2:p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by
     rw [hp_ct];simp [add_assoc]
   have h3:ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=hua.2;have h4:cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=hub.2;omega
 have hrep:Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← hfix_cnt,replicate_add,replicate_add]
   congr 1;congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [hrep,hq_ct,hp_ct];have hpair:({oL p a,oL p b}:Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [hpair,← hua.1,← hub.1];simp only [ca,cb];abel

private lemma _m {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_bb];exact _a1 p hab

private lemma _v {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_u p u).mpr hpu
 · have h2:2≤ m:=by omega
   have hct:p.cycleType={m}:=by
     have h1 : ∀ k ∈ p.cycleType,2≤ k:=fun k hk => two_le_of_mem_cycleType hk
     have hsub:p.cycleType≤ fullCycleType p:=by simp [fullCycleType]
     rw [hp] at hsub;rcases Multiset.le_singleton.mp hsub with h0 | hfull
     · exfalso
       have hsum:(fullCycleType p).sum=m:=by rw [hp];simp
       have hcard:(fullCycleType p).card=1:=by rw [hp];simp
       simp only [fullCycleType,h0,zero_add,Multiset.sum_zero,Nat.sub_zero,
         card_replicate] at hcard
       omega
     · exact hfull
   have hsupp:p.support.card=m:=by
     rw [← sum_cycleType,hct];simp
   have hsu:p.support=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using hsupp)
   have hne:p u≠ u:=mem_support.mp (hsu ▸ mem_univ u)
   have hcyc:p.IsCycle:=by
     rw [← Equiv.Perm.card_cycleType_eq_one,hct];simp
   have horb:_C p u=Finset.univ:=by
     ext x
     simp only [_k,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _E {m : ℕ} (p:Perm (Fin m)) (u:Fin m)
   {k : ℕ} {rest:Multiset ℕ} (h:fullCycleType p=oL p u::ₘk::ₘrest) :
   ∃ v:Fin m,¬ p.SameCycle u v∧oL p v=k:=by
 classical
 by_cases hk1:k=1
 · subst hk1
   have hcnt:(fullCycleType p).count 1=(Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
     have hno1:p.cycleType.count 1=0 :=
       count_eq_zero.mpr (fun h1 => by have:=two_le_of_mem_cycleType h1;omega)
     have hfix_card:(Finset.univ.filter (fun x:Fin m => p x=x)).card=m - p.cycleType.sum:=by
       rw [sum_cycleType]
       have hcompl:(Finset.univ.filter (fun x:Fin m => p x=x))=p.supportᶜ := by
         ext x;simp [mem_support]
       rw [hcompl,Finset.card_compl,Fintype.card_fin]
     simp [fullCycleType,count_add,hno1,hfix_card]
   by_cases hpu:p u=u
   · have hou:oL p u=1:=(_u p u).mpr hpu
     have hge2:1 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h,hou];simp
     obtain ⟨v,hv_mem,hvu⟩:=Finset.exists_mem_ne hge2 u;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hvu (hsc.eq_of_left hpu).symm,(_u p v).mpr hv_mem⟩
   · have hge1:0 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     obtain ⟨v,hv_mem⟩:=Finset.card_pos.mp hge1;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem),(_u p v).mpr hv_mem⟩
 · have hk_pos:0 < k:=by
     have hmem:k ∈ fullCycleType p:=by rw [h];simp
     simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,rfl⟩
     · have:=two_le_of_mem_cycleType hct;omega
     · omega
   have hk2:2≤ k:=by omega
   have hct_count : ∀ x,2≤ x→ (fullCycleType p).count x=p.cycleType.count x:=by
     intro x hx
     have hrep:(Multiset.replicate (m - p.cycleType.sum) 1).count x=0 :=
       count_eq_zero.mpr (fun hm => by
         have:=(mem_replicate.mp hm).2;omega)
     simp [fullCycleType,count_add,hrep]
   have hct_def:p.cycleType=p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
     Equiv.Perm.cycleType_def p
   by_cases hkeq:oL p u=k
   · have hpu:p u≠ u:=fun h1 => by have:=(_u p u).mpr h1;omega
     have hge2:2≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h,hkeq];simp
     rw [hct_def,Multiset.count_map] at hge2
     have hcard_f:1 < (p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
       have hfeq:(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card =
           (Multiset.filter (fun a:Perm (Fin m) => k=a.support.card) p.cycleFactorsFinset.val).card:=by
         change (Multiset.filter (fun c:Perm (Fin m) => c.support.card=k) p.cycleFactorsFinset.val).card=_
         congr 1;apply Multiset.filter_congr;intro c _;exact eq_comm
       omega
     obtain ⟨c,hc_mem,hne_c⟩:=Finset.exists_mem_ne hcard_f (p.cycleOf u);simp only [mem_filter] at hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0 < c.support.card)
     have hcv:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
     have hpv:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
     refine ⟨v,?_,?_⟩
     · intro hsc
       exact hne_c (by rw [← hcv,hsc.cycleOf_eq])
     · rw [_ax hpv,hcv,hc_mem.2]
   · have hge1:1≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     have hk_mem:k ∈ p.cycleType:=count_pos.mp (by omega)
     rw [hct_def,mem_map] at hk_mem;rcases hk_mem with ⟨c,hc_mem,hc_card⟩;have hc_cf:c ∈ p.cycleFactorsFinset:=hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0 < c.support.card)
     have hcv:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
     have hpv:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
     have hov:oL p v=k:=by rw [_ax hpv,hcv,hc_card]
     exact ⟨v,fun hsc => hkeq (by rw [_b hsc,hov]),hov⟩

private lemma _J {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_i p)=fullCycleType p+{1}:=by
 have hle:=_aO p;simp only [fullCycleType,_cv]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _L {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_cw p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_u,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_bg];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_u p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _ax hu_ne];exact ho
       · rw [Perm.mem_support,Perm.cycleOf_apply_self];exact hu_ne
     · rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have hcu:c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have hu_ne:p u≠ u:=by rw [← hcu];exact Perm.mem_support.mp hu_in
       have hc_eq:p.cycleOf u=c:=by
         have h1:p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0 | h0
         · rw [Perm.cycleOf_apply_self] at h0;exact hu_ne h0
         · exact Perm.mem_support.mp hu_in h0
       rw [_ax hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _a {d m : ℕ} {p:Perm (Fin d)}
   (hm:m ∈ fullCycleType p) : ∃ u:Fin d,oL p u=m:=by
 classical
 have hpos:0 < (fullCycleType p).count m:=count_pos.mpr hm
 have hm_pos:0 < m:=by
   by_contra h0
   have hm0:m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard:0 < (Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
   rw [← _L];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _a6 {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← count_pos];have h1:=_L p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _n {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_d p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm:m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p:Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_L,_L,_L]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_d p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_Q]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_a0]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have hdisj:Disjoint
       ((Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [Finset.disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,Finset.card_union_of_disjoint hdisj,
     card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _aQ {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_d x₁ x₂ * swap j₁ j₂) * (_d y₁ y₂ * swap i₁ i₂) * _d z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm:swap j₁ j₂ * _d y₁ y₂ = _d y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_aA]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_al y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_aA]
   | inr b =>
     simp only [Perm.mul_apply,_al]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_aA y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_al]
 calc (_d x₁ x₂ * swap j₁ j₂) * (_d y₁ y₂ * swap i₁ i₂) * _d z₁ z₂
     = _d x₁ x₂ * (swap j₁ j₂ * _d y₁ y₂) * swap i₁ i₂ * _d z₁ z₂ := by group
   _=_d x₁ x₂ * (_d y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _d z₁ z₂ := by rw [hcomm]
   _=_d x₁ x₂ * _d y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _d z₁ z₂ := by group
   _=_d x₁ x₂ * _d y₁ y₂ * _d z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_bA,_bA]
   _=1:=by rw [hxyz₁,hxyz₂,_cc]

private lemma _aC {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_d x₁ x₂ * swap j₁ j₂) (_d y₁ y₂ * swap i₁ i₂) (_d z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_aQ hxyz₁ hxyz₂ u₁ u₂;rw [_x hxyz'];set y':=_d y₁ y₂ * swap i₁ i₂;set z':=_d z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_d y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_d y₁ y₂).SameCycle i₁ a
     · have hb1:(_d y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_f (_d y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_f (_d y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_d y₁ y₂).SameCycle i₂ a
       · have hb2:(_d y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_f (_d y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_f (_d y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_X (_d y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_x hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_O y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_aA z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_x hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aZ y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_al z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _d y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_al]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact hreach_inl a b
   | inr b =>
     rcases hreach_inl a u₁ with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inr (y₂ u₂) b with ⟨g2,hg2,heq2⟩
     exact ⟨g2 * gb * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,
         heqb,heq2]⟩
 | inr a =>
   cases sq with
   | inr b => exact hreach_inr a b
   | inl b =>
     rcases hreach_inr a (y₂ u₂) with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inl u₁ b with ⟨g2,hg2,heq2⟩
     have hbinv:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr heqb.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,hbinv,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,heq2]⟩

private lemma _by {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_i x * ty;let y':=_i y * t;let z':=_i z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL z' e.succ=oL z e∧(∀ f:Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:_i y * t=ty * _i y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_H,_A]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_H,_A]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_A,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_i x * ty * (_i y * t) * _i z:=rfl
     _=_i x * ty * (ty * _i y) * _i z:=by rw [hty_conj]
     _=_i x * (ty * ty) * _i y * _i z:=by group
     _=_i x * _i y * _i z:=by simp [ty]
     _=_i (x * y * z):=by rw [← _bx,← _bx]
     _=1:=by rw [hxyz,_ck]
 have htr':Transitive x' y' z':=by
   rw [_x hmul];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0y:y' 0=(y u).succ:=by simp [y',t,_A]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau:a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_H,_A]⟩
     · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_A]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_U g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_i x).SameCycle (y u).succ 0:=_e x (y u);have hny : ¬ (_i y).SameCycle u.succ 0:=_e y u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_m (_i x) hnx;rw [_J,_y,_T] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_m (_i y) hny;rw [_J,_y,_T] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'=fullCycleType z+{1}:=_J z
 have hy_sc0:y'.SameCycle u.succ 0 :=
   (_f (_i y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=oL y u+1:=by
   rw [← _b hy_sc0,_M (_i y) hny,_y,_T]
 have hoL_z0:oL z' 0=1:=_T z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_i y).SameCycle u.succ e.succ:=fun h =>
     hne ((_q y u e).mp h)
   have h2 : ¬ (_i y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _e y e h.symm
   refine ⟨by rw [_K (_i y) h1 h2,_y],fun hsc => ?_⟩
   rcases (_f (_i y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_i y).SameCycle u.succ e.succ:=(_q y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_f (_i y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_M (_i y) hny,_y,_T,
     _b hse]
 · intro e;exact ⟨_y z e,fun f => _q z e f⟩

private lemma _aT {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_i x * ty;let y':=_i y;let z':=t * _i z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _i y=_i y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_H,_A]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_H,_A]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_A,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_i x * (ty * _i y) * (t * _i z):=by simp [x',y',z',mul_assoc]
     _=_i x * (_i y * t) * (t * _i z):=by rw [hty_conj]
     _=_i x * _i y * (t * t) * _i z:=by group
     _=_i x * _i y * _i z:=by simp [t]
     _=_i (x * y * z):=by rw [← _bx,← _bx]
     _=1:=by rw [hxyz,_ck]
 have htr':Transitive x' y' z':=by
   rw [_x hmul];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_H]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_A,_H,haz]⟩
     · have hne:(z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_A,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_U g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_i x).SameCycle (y u).succ 0:=_e x (y u);have hnz : ¬ (_i z).SameCycle u.succ 0:=_e z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_m (_i x) hnx;rw [_J,_y,_T] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_J y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_a1 (_i z) hnz;rw [_J,_y,_T] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_p (_i z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_T y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _b hz_sc0,_aq (_i z) hnz,_y,_T]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_i z).SameCycle u.succ e.succ:=fun h =>
     hne ((_q z u e).mp h)
   have h2 : ¬ (_i z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _e z e h.symm
   refine ⟨by rw [_at (_i z) h1 h2,_y],fun hsc => ?_⟩
   rcases (_p (_i z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_i z).SameCycle u.succ e.succ:=(_q z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_p (_i z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_aq (_i z) hnz,_y,_T,
     _b hse]
 · intro e;exact ⟨_y y e,fun f => _q y e f⟩

private lemma _bX {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _i x * t;let y':=t * _i y;let z':=_i z * t
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=t * _i x * (t * t) * _i y * _i z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_i x * _i y * _i z) * t:=by simp [t,mul_assoc]
     _=t * _i (x * y * z) * t:=by rw [← _bx,← _bx]
     _=1:=by rw [hxyz,_ck,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_x hmul];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_H]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_A,_H,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_A,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_H,_A]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_A]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_U g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_i y).SameCycle u.succ 0:=_e y u;have hnz : ¬ (_i z).SameCycle u.succ 0:=_e z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _i x * t⁻¹ by rw [← htinv],_bb,_J]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_a1 (_i y) hny;rw [_J,_y,_T] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_m (_i z) hnz;rw [_J,_y,_T] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_i y).SameCycle u.succ e.succ:=fun h =>
     hne ((_q y u e).mp h)
   have h2 : ¬ (_i y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _e y e h.symm
   refine ⟨by rw [_at (_i y) h1 h2,_y],fun hsc => ?_⟩
   rcases (_p (_i y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_i y).SameCycle u.succ e.succ:=(_q y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_p (_i y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_aq (_i y) hny,_y,_T,
     _b hse]
 · intro e hne
   have h1 : ¬ (_i z).SameCycle u.succ e.succ:=fun h =>
     hne ((_q z u e).mp h)
   have h2 : ¬ (_i z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _e z e h.symm
   refine ⟨by rw [_K (_i z) h1 h2,_y],fun hsc => ?_⟩
   rcases (_f (_i z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_i z).SameCycle u.succ e.succ:=(_q z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_f (_i z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_M (_i z) hnz,_y,_T,
     _b hse]

private lemma _cr {α : Type*} (p:Perm α) {a : α} (ha:p a=a) (k : ℤ) :
   (p ^ k) a=a:=by
 have hinv:p⁻¹ a=a:=by
   have h1:p⁻¹ (p a)=a:=_U p a
   rwa [ha] at h1
 induction k using Int.induction_on with
 | zero => rfl
 | succ n ih =>
   rw [zpow_add_one,Perm.mul_apply,ha,ih]
 | pred n ih =>
   rw [zpow_sub_one,Perm.mul_apply,hinv,ih]

private lemma _c0 {α : Type*} {p:Perm α} {a b : α} (ha:p a=a) :
   p.SameCycle a b↔a=b:=by
 constructor
 · rintro ⟨k,rfl⟩
   exact (_cr p ha k).symm
 · rintro rfl
   exact SameCycle.refl p a

private lemma _b3 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) (a : α) (m : ℕ) (hm:0 < m)
   (hper:(p ^ m) a=a)
   (hinj : ∀ i j : ℕ,i < m→ j < m→ (p ^ i) a=(p ^ j) a→ i=j) :
   oL p a=m ∧ ∀ w : α,p.SameCycle a w ↔ ∃ i : ℕ,i < m∧(p ^ i) a=w:=by
 classical
 have hchar : ∀ w : α,p.SameCycle a w ↔ ∃ i : ℕ,i < m∧(p ^ i) a=w:=by
   intro w;constructor
   · rintro ⟨t,rfl⟩
     have hnat_mul : ∀ q : ℕ,(p ^ (m * q)) a=a:=by
       intro q
       induction q with
       | zero => rfl
       | succ q ih =>
         rw [Nat.mul_succ,pow_add,Perm.mul_apply,hper,ih]
     have hnat : ∀ n : ℕ,∃ i : ℕ,i < m∧(p ^ i) a=(p ^ n) a:=by
       intro n;refine ⟨n % m,Nat.mod_lt n hm,?_⟩
       conv_rhs => rw [← Nat.div_add_mod n m,add_comm,pow_add,Perm.mul_apply,hnat_mul]
     cases t with
     | ofNat n =>
       rcases hnat n with ⟨i,hi,heq⟩
       exact ⟨i,hi,by simpa [zpow_natCast] using heq⟩
     | negSucc n =>
       let k:=n+1;have hk_le:k≤ m * k:=Nat.le_mul_of_pos_left k hm
       have hpos_eq:(p ^ (Int.negSucc n)) a=(p ^ (m * k - k)) a:=by
         have h1:(p ^ (k : ℤ)) ((p ^ (Int.negSucc n)) a)=a:=by
           rw [← Perm.mul_apply,← zpow_add]
           have hz:(k : ℤ)+Int.negSucc n=0:=by omega
           rw [hz,zpow_zero];rfl
         have h2:(p ^ (k : ℤ)) ((p ^ (m * k - k)) a)=a:=by
           rw [zpow_natCast,← Perm.mul_apply,← pow_add,
             show k+(m * k - k)=m * k by omega,hnat_mul]
         exact (p ^ (k : ℤ)).injective (h1.trans h2.symm)
       rcases hnat (m * k - k) with ⟨i,hi,heq⟩;exact ⟨i,hi,heq.trans hpos_eq.symm⟩
   · rintro ⟨i,_,rfl⟩
     exact _Z rfl
 have horb:_C p a=(Finset.range m).image (fun i => (p ^ i) a):=by
   ext w
   simp only [_k,mem_image,Finset.mem_range];exact hchar w
 refine ⟨?_,hchar⟩
 unfold oL
 rw [horb,Finset.card_image_of_injOn,Finset.card_range];intro i hi j hj hij;exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

private lemma _bB {d : ℕ} (p:Perm (Fin d)) :
   (fullCycleType p).count 0=0:=by
 refine count_eq_zero.mpr (fun hmem => ?_);simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
 · have:=two_le_of_mem_cycleType hct;omega
 · omega

private lemma _af {d k c : ℕ} {p:Perm (Fin d)}
   (hk:0 < k) (hd:k * c=d) (hoL : ∀ i:Fin d,oL p i=k) :
   fullCycleType p=Multiset.replicate c k:=by
 classical
 ext m
 by_cases hm:m=0
 · subst hm;rw [_bB,count_replicate]
   split_ifs with h
   · omega
   · rfl
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_L,count_replicate]
   by_cases hmk:m=k
   · subst hmk;simp only [ite_true]
     have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=m)=Finset.univ:=by
       ext u
       simp [hoL u]
     rw [hfilt,card_univ,Fintype.card_fin,hd]
   · simp only [Ne.symm hmk,ite_false,mul_zero]
     have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=m) = ∅ := by
       ext u
       simp [hoL u,Ne.symm hmk]
     rw [hfilt,Finset.card_empty]

private lemma _ak {m n : ℕ} (h:m=n) (x y z:Perm (Fin m)) :
   let e:=finCongr h;let x':=e.permCongr x;let y':=e.permCongr y;let z':=e.permCongr z
   (x * y * z=1→ x' * y' * z'=1) ∧
   (Transitive x y z→ Transitive x' y' z') ∧
   fullCycleType x'=fullCycleType x ∧
   fullCycleType y'=fullCycleType y ∧
   fullCycleType z'=fullCycleType z ∧
   (∀ a:Fin m,x' (e a)=e (x a)∧y' (e a)=e (y a)∧z' (e a)=e (z a)) ∧
   (∀ a:Fin m,oL x' (e a)=oL x a∧oL y' (e a)=oL y a∧oL z' (e a)=oL z a) ∧
   (∀ a b:Fin m,(x'.SameCycle (e a) (e b)↔x.SameCycle a b) ∧
     (y'.SameCycle (e a) (e b)↔y.SameCycle a b) ∧
     (z'.SameCycle (e a) (e b)↔z.SameCycle a b)):=by
 subst h
 refine ⟨fun h => h,fun h => h,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩,
   fun _ => ⟨rfl,rfl,rfl⟩,fun _ _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩⟩

private lemma _b4 {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let x':=_d x₁ x₂;let y':=_d y₁ y₂ * swap i₁ i₂;let z':=swap i₁ i₂ * _d z₁ z₂
   x' * y' * z'=1∧Transitive x' y' z':=by
 intro i₁ i₂ x' y' z'
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'
       = _d x₁ x₂ * _d y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _d z₁ z₂ := by
           simp only [x',y',z'];group
     _=_d x₁ x₂ * _d y₁ y₂ * _d z₁ z₂ := by rw [swap_mul_self,mul_one]
     _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_bA,_bA]
     _=1:=by rw [hxyz₁,hxyz₂,_cc]
 refine ⟨hxyz',?_⟩;rw [_bo hxyz'];set G:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))))
 have hx'_mem:x' ∈ G:=subset_closure (by simp)
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_d y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_d y₁ y₂).SameCycle i₁ a
     · have hb1:(_d y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_f (_d y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_f (_d y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_d y₁ y₂).SameCycle i₂ a
       · have hb2:(_d y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_f (_d y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_f (_d y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_X (_d y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_bo hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem s hs =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with hs1 | hs2
     · rw [hs1];exact ⟨x',hx'_mem,_aA x₁ x₂ a⟩
     · rw [hs2];exact hstep_y _ _ ((_O y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul g1 g2 _ _ ih1 ih2 =>
     rcases ih2 a with ⟨k2,hk2,heq2⟩;rcases ih1 (g2 a) with ⟨k1,hk1,heq1⟩
     exact ⟨k1 * k2,Subgroup.mul_mem G hk1 hk2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv g _ ih =>
     rcases ih (g⁻¹ a) with ⟨k,hk,heq⟩;rw [_w] at heq;exact ⟨k⁻¹,Subgroup.inv_mem G hk,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_bo hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem s hs =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with hs1 | hs2
     · rw [hs1];exact ⟨x',hx'_mem,_al x₁ x₂ a⟩
     · rw [hs2];exact hstep_y _ _ ((_aZ y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul g1 g2 _ _ ih1 ih2 =>
     rcases ih2 a with ⟨k2,hk2,heq2⟩;rcases ih1 (g2 a) with ⟨k1,hk1,heq1⟩
     exact ⟨k1 * k2,Subgroup.mul_mem G hk1 hk2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv g _ ih =>
     rcases ih (g⁻¹ a) with ⟨k,hk,heq⟩;rw [_w] at heq;exact ⟨k⁻¹,Subgroup.inv_mem G hk,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _d y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_al]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact hreach_inl a b
   | inr b =>
     rcases hreach_inl a u₁ with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inr (y₂ u₂) b with ⟨g2,hg2,heq2⟩
     exact ⟨g2 * gb * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,
         show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,heqb,heq2]⟩
 | inr a =>
   cases sq with
   | inr b => exact hreach_inr a b
   | inl b =>
     rcases hreach_inr a (y₂ u₂) with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inl u₁ b with ⟨g2,hg2,heq2⟩
     have hbinv:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr heqb.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1,
       by rw [Perm.mul_apply,Perm.mul_apply,heq1,hbinv,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,heq2]⟩

private lemma _bS (i:Fin 2):oL (swap (0:Fin 2) 1) i=2:=by
 have h01:(0:Fin 2)≠ 1:=by decide
 have hper:((swap (0:Fin 2) 1) ^ 2) i=i:=by
   rw [pow_two,swap_mul_self];rfl
 have hne:swap (0:Fin 2) 1 i≠ i:=by
   fin_cases i
   · simp [h01.symm]
   · simp [h01]
 have h:=_b3 (swap (0:Fin 2) 1) i 2 (by omega) hper (by
   intro a b ha hb hab
   rcases a with _ | _ | a <;> rcases b with _ | _ | b
   · rfl
   · exact absurd hab.symm hne
   · omega
   · exact absurd hab hne
   · rfl
   · omega
   · omega
   · omega
   · omega)
 exact h.1

private lemma _aU:fullCycleType (swap (0:Fin 2) 1)={2}:=by
 simpa using _af (d:=2) (k:=2) (c:=1)
   (p:=swap (0:Fin 2) 1) (by omega) (by omega) _bS

private lemma _bF:fullCycleType (1:Perm (Fin 2))={1,1}:=by
 have hoL : ∀ i:Fin 2,oL (1:Perm (Fin 2)) i=1:=fun i =>
   (_u (1:Perm (Fin 2)) i).mpr rfl
 have h:=_af (d:=2) (k:=1) (c:=2)
   (p:=(1:Perm (Fin 2))) (by omega) (by omega) hoL
 simpa [replicate_succ] using h

private lemma _bR {d : ℕ} {x y z:Perm (Fin d)}
   (hxyz:x * y * z=1) (htr:Transitive x y z) (p:Fin d) :
   ∃ (x' y' z':Perm (Fin (d+2))) (ι : Fin d ↪ Fin (d+2)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+{2} ∧
     fullCycleType y'+{oL y p}=fullCycleType y+{oL y p+1}+{1} ∧
     fullCycleType z'+{oL z p}=fullCycleType z+{oL z p+2} ∧
     oL y' (ι p)=oL y p+1∧oL z' (ι p)=oL z p+2 ∧
     (∀ v:Fin d,x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,y.SameCycle p v→ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y p+1) ∧
     (∀ v:Fin d,¬ y.SameCycle p v→ ¬ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y v) ∧
     (∀ v:Fin d,z.SameCycle p v→ z'.SameCycle (ι p) (ι v)∧oL z' (ι v)=oL z p+2) ∧
     (∀ v:Fin d,¬ z.SameCycle p v→ ¬ z'.SameCycle (ι p) (ι v)∧oL z' (ι v)=oL z v ∧
       (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)∧z' (ι v) = ι (z v)):=by
 let x₂ : Perm (Fin 2):=swap 0 1;let y₂ : Perm (Fin 2):=1;let z₂ : Perm (Fin 2):=swap 0 1
 have hxyz₂ : x₂ * y₂ * z₂ = 1:=by simp [x₂,y₂,z₂]
 have htr₂ : Transitive x₂ y₂ z₂ := by
   rw [_x hxyz₂];intro i j
   fin_cases i <;> fin_cases j
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨z₂,subset_closure (by simp),by decide⟩
   · exact ⟨z₂,subset_closure (by simp),by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 let ι : Fin d ↪ Fin (d+2) :=
   ⟨fun i => finSumFinEquiv (Sum.inl i),fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
 let i₁ : Fin (d+2) := ι p;let i₂ : Fin (d+2):=finSumFinEquiv (Sum.inr (0:Fin 2));let x':=_d x x₂;let y':=_d y y₂ * swap i₁ i₂;let z':=swap i₁ i₂ * _d z z₂;have hglue:=_b4 hxyz hxyz₂ htr htr₂ p 0;have hny : ¬ (_d y y₂).SameCycle i₁ i₂ := _l y y₂ p 0;have hnz : ¬ (_d z z₂).SameCycle i₁ i₂ := _l z z₂ p 0;have hoL_y1 : ∀ v:Fin d,oL (_d y y₂) (ι v)=oL y v:=fun v => _Q y y₂ v;have hoL_z1 : ∀ v:Fin d,oL (_d z z₂) (ι v)=oL z v:=fun v => _Q z z₂ v
 have hoL_y2:oL (_d y y₂) i₂ = 1:=by
   rw [show i₂ = finSumFinEquiv (Sum.inr (0:Fin 2)) from rfl,_a0,
     (_u y₂ 0).mpr rfl]
 have hoL_z2:oL (_d z z₂) i₂ = 2:=by
   rw [show i₂ = finSumFinEquiv (Sum.inr (0:Fin 2)) from rfl,_a0,_bS]
 have hfx:fullCycleType x'=fullCycleType x+{2}:=by
   rw [_n,_aU]
 have hfy:fullCycleType y'+{oL y p}=fullCycleType y+{oL y p+1}+{1}:=by
   have h:=_m (_d y y₂) hny
   rw [_n,_bF,
     show i₁ = ι p from rfl,hoL_y1 p,hoL_y2] at h
   have hp1:({oL y p,1}:Multiset ℕ)={oL y p}+{1}:=rfl;have hp2:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [hp1,hp2] at h
   have h1:(fullCycleType y'+{oL y p})+{1}=(fullCycleType y+{oL y p+1}+{1})+{1}:=by
     calc (fullCycleType y'+{oL y p})+{1}
         = fullCycleType y'+({oL y p}+{1}):=by ac_rfl
       _=fullCycleType y+({1}+{1})+{oL y p+1}:=h
       _=(fullCycleType y+{oL y p+1}+{1})+{1}:=by ac_rfl
   exact add_right_cancel h1
 have hfz:fullCycleType z'+{oL z p}=fullCycleType z+{oL z p+2}:=by
   have h:=_a1 (_d z z₂) hnz
   rw [_n,_aU,
     show i₁ = ι p from rfl,hoL_z1 p,hoL_z2] at h
   have hp1:({oL z p,2}:Multiset ℕ)={oL z p}+{2}:=rfl;rw [hp1] at h
   have h1:(fullCycleType z'+{oL z p})+{2}=(fullCycleType z+{oL z p+2})+{2}:=by
     calc (fullCycleType z'+{oL z p})+{2}
         = fullCycleType z'+({oL z p}+{2}):=by ac_rfl
       _=fullCycleType z+{2}+{oL z p+2}:=h
       _=(fullCycleType z+{oL z p+2})+{2}:=by ac_rfl
   exact add_right_cancel h1
 have hoLy':oL y' i₁ = oL y p+1:=by
   rw [_M (_d y y₂) hny,show i₁ = ι p from rfl,hoL_y1 p,hoL_y2]
 have hoLz':oL z' i₁ = oL z p+2:=by
   rw [_aq (_d z z₂) hnz,show i₁ = ι p from rfl,hoL_z1 p,hoL_z2]
 refine ⟨x',y',z',ι,hglue.1,hglue.2,hfx,hfy,hfz,hoLy',hoLz',?_,?_,?_,?_,?_⟩
 · intro v;exact ⟨_aA x x₂ v,_Q x x₂ v,fun w => _O x x₂ v w⟩
 · intro v hv;have h1:(_d y y₂).SameCycle i₁ (ι v):=(_O y y₂ p v).mpr hv;have hsc:y'.SameCycle i₁ (ι v):=(_f (_d y y₂) hny (ι v)).mpr (Or.inl h1)
   exact ⟨hsc,by rw [← _b hsc,hoLy']⟩
 · intro v hv;have h1 : ¬ (_d y y₂).SameCycle i₁ (ι v):=fun h => hv ((_O y y₂ p v).mp h);have h2 : ¬ (_d y y₂).SameCycle i₂ (ι v):=fun h => _l y y₂ v 0 h.symm
   refine ⟨?_,by rw [_K (_d y y₂) h1 h2,hoL_y1 v]⟩
   intro hsc;rcases (_f (_d y y₂) hny (ι v)).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro v hv;have h1:(_d z z₂).SameCycle i₁ (ι v):=(_O z z₂ p v).mpr hv;have hsc:z'.SameCycle i₁ (ι v):=(_p (_d z z₂) hnz (ι v)).mpr (Or.inl h1)
   exact ⟨hsc,by rw [← _b hsc,hoLz']⟩
 · intro v hv;have h1 : ¬ (_d z z₂).SameCycle i₁ (ι v):=fun h => hv ((_O z z₂ p v).mp h);have h2 : ¬ (_d z z₂).SameCycle i₂ (ι v):=fun h => _l z z₂ v 0 h.symm
   have hnsc : ¬ z'.SameCycle i₁ (ι v):=by
     intro hsc;rcases (_p (_d z z₂) hnz (ι v)).mp hsc with ha | hb
     · exact h1 ha
     · exact h2 hb
   have hne1 : ι (z v)≠ i₁ := by
     intro heq;have hzv:z v=p := ι.injective heq;apply hv;refine ⟨-1,?_⟩;rw [zpow_neg_one];exact (Perm.inv_eq_iff_eq).mpr hzv.symm
   have hne2 : ι (z v)≠ i₂ := fun heq => Sum.inl_ne_inr (finSumFinEquiv.injective heq)
   have hz_eq:z' (ι v) = ι (z v):=by
     change swap i₁ i₂ (_d z z₂ (finSumFinEquiv (Sum.inl v))) = ι (z v)
     rw [_aA,show finSumFinEquiv (Sum.inl (z v)) = ι (z v) from rfl,
       swap_apply_of_ne_of_ne hne1 hne2]
   refine ⟨hnsc,by rw [_at (_d z z₂) h1 h2,hoL_z1 v],
     fun w => by
       rw [_am (_d z z₂) h1 h2]
       exact _O z z₂ v w,hz_eq⟩

private def _a5 (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _as {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_a5 d b c):_a5 d' b c:=by
 subst h;exact ht

private lemma _az {d : ℕ} {b c:Multiset ℕ}
   (ht:_a5 d b c):_a5 d c b:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
     rcases hs with hs | hs | hs <;> rw [hs]
     · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 have hzi:z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hface_iff : ∀ w:Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_aa,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv:oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_k];exact _aa x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_F,hfx,add_comm]
 · rw [_F,hfz]
 · rw [_F,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_aa z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_aa y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _cg:_a5 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_au (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _ch (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c:Multiset ℕ},
   k≤ d →
   (∃ (x y z:Perm (Fin d)) (g u:Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     (∀ v:Fin d,∃ w:Fin d,y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v:Fin d,∃ w:Fin d,z.SameCycle v w∧x.SameCycle g (y w))) →
   ∃ (x y z:Perm (Fin (d+r))) (g u:Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     (∀ v:Fin (d+r),∃ w:Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v:Fin (d+r),∃ w:Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero => intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bX hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _i x * t;let y':=t * _i y;let z':=_i z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_i x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _i x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _i x * t⁻¹) ^ n=t * (_i x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _i x * t⁻¹) ^ n=t * (_i x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_C x' g').card=(_C (_i x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_k] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_k] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_k,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_y,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _i x * t)=_;rw [hfx',hfx]
     have hrep:Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy'':fullCycleType y'=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy'
     have h1:fullCycleType y'+{s1+r}=(s1+(r+1))::ₘb+{s1+r}:=by
       rw [hfy',show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hfz'':fullCycleType z'=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz'
     have h1:fullCycleType z'+{s2+r}=(s2+(r+1))::ₘc+{s2+r}:=by
       rw [hfz',show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hy_face_lift : ∀ e:Fin (d+r),x.SameCycle g (y e)→ x'.SameCycle g' (y' e.succ):=by
     intro e he;rw [hsc_x']
     have h1:t g'=g.succ:=by simp [g',t]
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_A]
     rw [h1,h2,_bJ];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_H]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_H]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_a3 y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_a3 y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_a2 z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_a2 z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _ad {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_a5 d b ((y0 - m)::ₘc)) :
   _a5 (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _a hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _b hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _b hu_face,hgoL]
 rcases _aT hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_i x * swap (y u).succ (0:Fin (d+1));let y1:=_i y;let z1:=swap u.succ (0:Fin (d+1)) * _i z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_a2 x (y u) g (y u)).mpr hu_face;rw [_b hsc_gu];have hns : ¬ (_i x).SameCycle (y u).succ 0:=_e x (y u);have ho:=_M (_i x) hns;rw [_y,_T,hxu_oL,hk_eq] at ho;exact ho
 have hfx1':fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL,hk_eq] at hfx1
   have h1:fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1]
     have hrep:d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
     rw [hrep];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hfy1':fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1':fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h1:fullCycleType z1+{y0 - m}=(y0 - m+1)::ₘc+{y0 - m}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hx1_g0:x1.SameCycle g1 0:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_a2 x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_H]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_H] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_bJ y e w).mpr hw1,
       by simpa [y1,_A] using (_a2 x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_H] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_a3 z u e w).mpr hw1,
       by simpa [y1,_A] using (_a2 x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _ch (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _as hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _cl {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_a5 d b c) :
   _a5 (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
 by_cases hg1:g=1
 · subst hg1;simp only [mul_one,one_mul,Multiset.map_id'];exact ht
 have hg2:2≤ g:=by omega
 rcases ht with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 let z0:Fin g:=⟨0,by omega⟩
 let glast:Fin g:=⟨g - 1,by omega⟩
 have hnot0 : ¬ (0 < z0.val):=by change ¬ (0 < 0);omega
 have hnot_glast : ¬ (glast.val+1 < g):=by change ¬ (g - 1+1 < g);omega
 let Xp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p => if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩ => by by_cases hk:k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩ => by by_cases hk:k=z0 <;> simp [hk] }
 let Yp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,glast)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_U,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_w,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_U,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_w,hkl] }
 have hXYZ:Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk:0 < k.val
   · have hZp_v:Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have hlt:k.val - 1+1 < g:=by omega
     have hkeq:(⟨k.val - 1+1,hlt⟩:Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have hYp_v:Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by
       change (if h:k.val - 1+1 < g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos hlt,hkeq]
     have hne0:k≠ z0:=fun h => by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have hXp_v:Xp (e,k)=(e,k):=by simp [Xp,hne0]
     rw [hZp_v,hYp_v,hXp_v]
   · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
     have hZp_v:Zp (e,k)=(z e,glast):=by simp [Zp,hk]
     have hYp_v:Yp (z e,glast)=(y (z e),z0):=by
       change (if h:glast.val+1 < g then (z e,⟨glast.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg hnot_glast]
     have hXp_v:Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have hxyz_e:x (y (z e))=e:=by
       have:=congrArg (fun p:Perm (Fin d) => p e) hxyz;simpa [Perm.mul_apply] using this
     rw [hZp_v,hYp_v,hXp_v,hxyz_e,hkz]
 have hYp_pow : ∀ (e:Fin d) (j : ℕ) (hj:j < g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [z0]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have hYp_g : ∀ e:Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have hpow:Yp ^ g=Yp * Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply,hYp_pow e (g - 1) (by omega)]
   have hnot : ¬ (g - 1+1 < g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,hnot,↓reduceDIte]
 have hYp_mg : ∀ (e:Fin d) (n : ℤ),(Yp ^ (n * (g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1:((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hYp_g ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_w]
 have hZp_pow_down : ∀ (e:Fin d) (j : ℕ),j < g→ (Zp ^ j) (e,glast)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [glast]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     have hpos:0 < g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,hpos,↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have hZp_g : ∀ e:Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have hpow:Zp ^ g=Zp ^ (g - 1) * Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply]
   have hz_step:Zp (e,z0)=(z e,glast):=by
     simp only [Zp,Equiv.coe_fn_mk,hnot0,↓reduceDIte]
   rw [hz_step,hZp_pow_down (z e) (g - 1) (by omega)]
   exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have hZp_mg : ∀ (e:Fin d) (n : ℤ),(Zp ^ (n * (g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1:((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_w]
 have hYp_sc_k : ∀ (e:Fin d) (k:Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,glast) (e,k):=fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq:(⟨g - 1 - (g - 1 - k.val),by omega⟩:Fin g)=k:=Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2:Fin d) (k1 k2:Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hred:Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq:m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0:0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg:r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hYp_mg] at hm;have hrn:r=(r.toNat : ℤ):=(Int.toNat_of_nonneg hr0).symm
     rw [hrn,zpow_natCast,hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
     have h1:(y ^ q) e1=e2:=congrArg Prod.fst hm;exact ⟨q,h1⟩
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hYp_mg,hn]⟩
 have hZp_sc_iff : ∀ (e1 e2:Fin d) (k1 k2:Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hsc0 : ∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
   have hred:Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
      fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq:m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0:0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg:r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hZp_mg] at hm
     by_cases hr_zero:r=0
     · rw [hr_zero,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     · have hr1:r=(r.toNat - 1 : ℕ)+1:=by omega
       have hr_lt:r.toNat - 1 < g:=by omega
       rw [hr1,zpow_add_one,Perm.mul_apply] at hm
       have hz_s:Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),glast):=by simp [Zp,z0]
       rw [hz_s,zpow_natCast,hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm;have h2:=congrArg (fun p:Fin d × Fin g => p.2.val) hm;simp [z0] at h2;omega
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hZp_mg,hn]⟩
 have hXp_pow : ∀ (e:Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       zpow_add,zpow_one,Perm.mul_apply]
     simp [Xp]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [Perm.inv_eq_iff_eq];simp [Xp]
 have hXp_sc0 : ∀ (e1 e2:Fin d) (k:Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0∧x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   · rintro ⟨n,hn⟩;rw [hXp_pow] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   · rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [hXp_pow,hn]⟩
 have hXp_fix : ∀ (e:Fin d) (k:Fin g),k≠ z0→ Xp (e,k)=(e,k):=fun e k hk => by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d * g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
   MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply : ∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u => by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have hXYZ':X * Y * Z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZ,map_one]
 have htr':Transitive X Y Z:=by
   rw [_x hXYZ'];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
   have hY_mem:Y ∈ G:=subset_closure (by simp)
   have hZ_mem:Z ∈ G:=subset_closure (by simp)
   have hlift_k : ∀ (e:Fin d) (k:Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem hY_mem _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ e:Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
     intro p0 hp0
     induction hp0 using closure_induction with
     | mem s hs =>
       intro e;rcases hs with rfl | rfl
       · exact ⟨Y ^ g,G.pow_mem hY_mem _,by
           change (Φ Yp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hYp_g]⟩
       · exact ⟨Z ^ g,G.pow_mem hZ_mem _,by
           change (Φ Zp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hZp_g]⟩
     | one => intro e;exact ⟨1,G.one_mem,rfl⟩
     | mul a b _ _ iha ihb =>
       intro e;rcases ihb e with ⟨pb,hpb,hb⟩;rcases iha (b e) with ⟨pa,hpa,ha⟩
       exact ⟨pa * pb,G.mul_mem hpa hpb,by rw [Perm.mul_apply,hb,ha];rfl⟩
     | inv a _ iha =>
       intro e;rcases iha (a⁻¹ e) with ⟨pa,hpa,ha⟩;refine ⟨pa⁻¹,G.inv_mem hpa,?_⟩;rw [Perm.inv_eq_iff_eq];simpa using ha.symm
   intro i j;rcases φ.surjective i with ⟨⟨ei,ki⟩,rfl⟩;rcases φ.surjective j with ⟨⟨ej,kj⟩,rfl⟩;rcases hlift_k ei ki with ⟨p1,hp1,h1⟩;rcases htr_yz ei ej with ⟨p0,hp0,h0⟩;rcases hlift_yz p0 hp0 ei with ⟨p2,hp2,h2⟩;rcases hlift_k ej kj with ⟨p3,hp3,h3⟩;refine ⟨p3 * p2 * p1⁻¹,G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1),?_⟩;rw [Perm.mul_apply,Perm.mul_apply,Perm.inv_eq_iff_eq.mpr h1.symm,h2,h0,h3]
 have hsc_congr : ∀ (P:Perm (Fin d × Fin g)) (u v:Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have hoL_congr : ∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha;rw [_k] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_k,hsc_congr];exact _k.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_C Yp (e,k)=_C y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_k,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_C Zp (e,k)=_C z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_k,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_k,hXp_sc0] at h;exact _k.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_k,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_k.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_k.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_u Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _a h with ⟨u,hu⟩;exact (_cw _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _a hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _cw p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_L]
   have hcard_eq:(Finset.univ.filter (fun u:Fin (d * g) => oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu;rw [mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=hoL_P (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← hoL_congr,Equiv.apply_symm_apply];exact hu.2
     · intro u1 _ u2 _ h;exact φ.symm.injective h
     · intro v hv;rw [mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [mem_filter];refine ⟨mem_univ _,?_⟩;rw [hoL_congr,hoL_P];exact hv.2
   rw [hcard_eq]
   by_cases hdvd:g ∣ m
   · rcases hdvd with ⟨q,rfl⟩
     have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=g * q) =
         (Finset.univ.filter (fun e:Fin d => oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega:g≠ 0)]
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _L]
     have hcnt:((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp:Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0:((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx':fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add:fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0:m=0
     · subst hm0
       have h1:(fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h => by
         rcases _a h with ⟨u,hu⟩;exact (_cw _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _a h with ⟨u,hu⟩;exact (_cw _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_L,count_add,mul_add,_L]
     have hcard_eq:(Finset.univ.filter (fun u:Fin (d * g) => oL X u=m)).card =
         (Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu;rw [mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← hoL_congr];simpa using hu.2⟩
       · intro u1 _ u2 _ h;exact φ.symm.injective h
       · intro v hv;rw [mem_filter] at hv
         exact ⟨φ v,mem_filter.mpr ⟨mem_univ _,by rw [hoL_congr];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1:m=1
     · subst hm1
       have hpart:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=1) =
           ((Finset.univ.filter (fun e:Fin d => oL x e=1)) ×ˢ ({z0}:Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,mem_union,Finset.mem_product,
           mem_singleton,Finset.mem_erase]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         count_replicate_self,one_mul]
       rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e:Fin d => oL x e=m)) ×ˢ ({z0}:Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,Finset.mem_product,mem_singleton]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd:b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx:(fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aO x;omega
     rw [hsumx] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have:d - (b.card+c.card - 1)+d * (g - 1)=d * g - (b.card+c.card - 1):=by
     have hdg:d+d * (g - 1)=d * g:=by
       calc d+d * (g - 1)=d * 1+d * (g - 1):=by ring
         _=d * (1+(g - 1)):=by rw [← Nat.mul_add]
         _=d * g:=by congr 1;omega
     omega
   rw [this]
 have hcard_map:(b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 refine ⟨X,Y,Z,φ (gf,z0),hXYZ',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hcard_map,hoL_congr,hoL_X0,hgoL]
 · rw [hcard_map];exact hfx'
 · rw [← hfy];exact hmap_fct Yp y hoL_Y
 · rw [← hfz];exact hmap_fct Zp z hoL_Z
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hyf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw:Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hzf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw:Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩

private lemma _aW {d xb yc : ℕ} {b c:Multiset ℕ}
   (hb3:3≤ b.card) (hc3:3≤ c.card)
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ x ∈ c,0 < x)
   (hbsum:b.sum=d) (hcsum:c.sum=d)
   (hg1:(b+c).gcd=1) (hle:b.card+c.card - 1≤ d)
   (hxb_in:xb ∈ b) (hxb_b : ∀ y ∈ b,xb≤ y) (hxb_c : ∀ y ∈ c,xb≤ y)
   (hyc_in:yc ∈ c) (hxb_lt:xb < yc) :
   ∃ y ∈ c,xb < y ∧
     ((b.erase xb)+((y - xb)::ₘ(c.erase y))).gcd * (b.card+c.card - 2)≤ d - xb:=by
 set b_rest:=b.erase xb
 have hbr_sum:b_rest.sum=d - xb:=by
   have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
 have hbr_card:b_rest.card=b.card - 1:=card_erase_of_mem hxb_in;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(b_rest+c1).gcd
 by_cases h1:g1 * (b.card+c.card - 2)≤ d - xb
 · exact ⟨yc,hyc_in,hxb_lt,h1⟩
 · have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
     _aN (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_ap (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (mem_of_mem_erase h)
       · rcases mem_cons.mp h with rfl | h'
         · omega
         · exact hcpos z (mem_of_mem_erase h'))
     by_contra hlt;have hg1_1:g1=1:=by omega
     rw [hg1_1,one_mul] at h1;omega
   have hce_ne:c.erase yc≠ 0:=by
     intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hyc_in] at this;simp at this;omega
   rcases exists_mem_of_ne_zero hce_ne with ⟨y2,hy2_er⟩;have hy2_in:y2 ∈ c:=mem_of_mem_erase hy2_er;have hg1_dvd_br : ∀ z ∈ b_rest,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
   have hg1_dvd_c1 : ∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
   have hg1_dvd_sub1:g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have hg1_ndvd_xb : ¬ g1 ∣ xb:=by
     intro hdvd
     have hdvd_yc:g1 ∣ yc:=by
       have:yc=(yc - xb)+xb:=by omega
       rw [this];exact Nat.dvd_add hg1_dvd_sub1 hdvd
     have hall : ∀ z ∈ b+c,g1 ∣ z:=by
       intro z hz;rcases mem_add.mp hz with h | h
       · by_cases hzx:z=xb;rwa [hzx];exact hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h)
       · by_cases hzy:z=yc;rwa [hzy];exact hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h)
     have h1':g1 ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr hall
     rw [hg1] at h1';have:=Nat.le_of_dvd (by decide) h1';omega
   have hxb_lt2:xb < y2:=by
     have hle2:xb≤ y2:=hxb_c y2 hy2_in;have hne2:y2≠ xb:=fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er);omega
   set c2:=(y2 - xb)::ₘ(c.erase y2);set g2:=(b_rest+c2).gcd
   by_cases h2:g2 * (b.card+c.card - 2)≤ d - xb
   · exact ⟨y2,hy2_in,hxb_lt2,h2⟩
   · exfalso
     have hg2_ge2:2≤ g2:=by
       have hg2_pos:0 < g2:=_ap (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (mem_of_mem_erase h)
         · rcases mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (mem_of_mem_erase h'))
       by_contra hlt;have hg2_1:g2=1:=by omega
       rw [hg2_1,one_mul] at h2;omega
     have hg2_dvd_br : ∀ z ∈ b_rest,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
     have hcop:Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_cu hyc_in hy2_er))
       have hp_xb:p ∣ xb:=by
         have hsub:p ∣ yc - xb:=dvd_trans hp1 hg1_dvd_sub1
         have:xb=yc - (yc - xb):=by omega
         rw [this];exact Nat.dvd_sub hp_yc hsub
       have hall : ∀ z ∈ b+c,p ∣ z:=by
         intro z hz;rcases mem_add.mp hz with h | h
         · by_cases hzx:z=xb;rwa [hzx];exact dvd_trans hp1 (hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h))
         · by_cases hzy:z=yc;rwa [hzy];exact dvd_trans hp1 (hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h))
       rw [← hg1];exact Multiset.dvd_gcd.mpr hall
     have hbr_ge:b_rest.card * (g1 * g2)≤ b_rest.sum:=by
       apply _h;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card:c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [card_erase_of_mem hy2_er,card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge:c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _h;intro z hz;have hz1:z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc:z ∈ c:=mem_of_mem_erase hz1
       have hz2:z ∈ c.erase y2:=by
         have h1':=cons_erase hy2_er;have h2':=cons_erase hyc_in
         have h3':c=y2::ₘyc::ₘc_rem:=by
           rw [← h2',← h1',cons_swap]
         have h4':c.erase y2=yc::ₘc_rem:=by rw [h3',Multiset.erase_cons_head]
         rw [h4'];exact mem_cons_of_mem hz
       exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
     have hcr_sum_le:c_rem.sum+2≤ d - xb:=by
       have h1':=congrArg Multiset.sum (cons_erase hy2_er);have h2':=congrArg Multiset.sum (cons_erase hyc_in);rw [hcsum,sum_cons] at h2';rw [sum_cons] at h1';have hyc_pos:=hcpos yc hyc_in;dsimp only [c_rem];omega
     have hsum_ineq:(b.card+c.card - 3) * (g1 * g2)+2≤ 2 * (d - xb):=by
       have hA:(b.card - 1) * (g1 * g2)≤ d - xb:=by rwa [hbr_card,hbr_sum] at hbr_ge
       have hB:(c.card - 2) * (g1 * g2)+2≤ d - xb:=by
         rw [hcr_card] at hcr_ge;omega
       have hC:(b.card+c.card - 3) * (g1 * g2)=(b.card - 1) * (g1 * g2)+(c.card - 2) * (g1 * g2):=by
         rw [← Nat.add_mul];congr 1;omega
       omega
     have hne_g:g1≠ g2:=by
       intro heq
       have:g1 ∣ Nat.gcd g1 g1:=by rw [Nat.gcd_self]
       rw [Nat.Coprime,← heq] at hcop;rw [hcop] at this
       have:=Nat.le_of_dvd (by decide) this;omega
     set mn:=min g1 g2
     have hmn_pos:0 < mn:=by omega
     have h3mn:3 * mn≤ g1 * g2:=by
       by_cases hle':g1≤ g2
       · have hmn_eq:mn=g1:=min_eq_left hle'
         have hg2_3:3≤ g2:=by omega
         rw [hmn_eq,mul_comm 3 g1];exact Nat.mul_le_mul_left g1 hg2_3
       · have hmn_eq:mn=g2:=min_eq_right (le_of_not_ge hle')
         have hg1_3:3≤ g1:=by omega
         rw [hmn_eq];exact Nat.mul_le_mul_right g2 hg1_3
     have hmn_lt:d - xb < mn * (b.card+c.card - 2):=by
       by_cases hle':g1≤ g2
       · have hmn_eq:mn=g1:=min_eq_left hle';rw [hmn_eq];omega
       · have hmn_eq:mn=g2:=min_eq_right (le_of_not_ge hle');rw [hmn_eq];omega
     have hcontra:3 * mn * (b.card+c.card - 3) < 2 * mn * (b.card+c.card - 2):=by
       have hL:(b.card+c.card - 3) * (3 * mn)≤ (b.card+c.card - 3) * (g1 * g2) :=
         Nat.mul_le_mul_left _ h3mn
       have hL':3 * mn * (b.card+c.card - 3)=(b.card+c.card - 3) * (3 * mn):=by ring
       have hR':2 * mn * (b.card+c.card - 2)=2 * (mn * (b.card+c.card - 2)):=by ring
       omega
     have hcontra2:mn * (3 * (b.card+c.card - 3)) < mn * (2 * (b.card+c.card - 2)):=by
       calc mn * (3 * (b.card+c.card - 3))=3 * mn * (b.card+c.card - 3):=by ring
         _ < 2 * mn * (b.card+c.card - 2):=hcontra
         _=mn * (2 * (b.card+c.card - 2)):=by ring
     have hcontra3:3 * (b.card+c.card - 3) < 2 * (b.card+c.card - 2) :=
       Nat.lt_of_mul_lt_mul_left hcontra2
     omega

private lemma _W (n : ℕ) :
   ∀ {d : ℕ} {b c:Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _a5 d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _a5 d b c:=by
     intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle;have hb_pos_c:1≤ b.card:=card_pos.mpr hb0;have hc_pos_c:1≤ c.card:=card_pos.mpr hc0
     by_cases hb1:b.card=1
     · rcases card_eq_one.mp hb1 with ⟨bv,rfl⟩
       have hbv:bv=d:=by simpa using hbsum
       subst bv
       have hn1:1+c.card=n:=by simpa using hn
       by_cases hc1:c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv:cv=d:=by simpa using hcsum
         subst cv
         have hd1:d=1:=by
           have hdvd:d ∣ ({d}+{d}:Multiset ℕ).gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
             simp only [mem_add,Multiset.mem_singleton] at hx
             rcases hx with rfl | rfl <;> exact dvd_refl _)
           rw [hgcd] at hdvd
           have hd_pos:0 < d:=hbpos d (by simp)
           have:=Nat.le_of_dvd (by decide) hdvd
           omega
         subst hd1;exact _cg
       · rcases exists_mem_of_ne_zero hc0 with ⟨c0,hc0_in⟩;set c_rest:=c.erase c0
         have hcr_ne:c_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hc0_in] at this;simp at this;omega
         have hcr_pos : ∀ x ∈ c_rest,0 < x:=fun x hx => hcpos x (mem_of_mem_erase hx)
         have hcr_sum:c_rest.sum=d - c0:=by
           have:=congrArg Multiset.sum (cons_erase hc0_in);rw [hcsum,sum_cons] at this;dsimp only [c_rest];omega
         have hc0_lt:c0 < d:=by
           rcases exists_mem_of_ne_zero hcr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hcr_pos z hz;omega
         have hcr_card:c_rest.card=c.card - 1:=card_erase_of_mem hc0_in
         have hgd':({d - c0}+c_rest).gcd * (({d - c0}:Multiset ℕ).card+c_rest.card - 1)≤ d - c0:=by
           have h1:c_rest.card * ({d - c0}+c_rest).gcd≤ c_rest.sum :=
             _h (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [card_singleton];rw [hcr_sum] at h1
           have:1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_az hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_h (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_ad (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_az (_as (d':=d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1:c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv:cv=d:=by simpa using hcsum
         subst cv
         have hn1:b.card+1=n:=by simpa using hn
         rcases exists_mem_of_ne_zero hb0 with ⟨b0,hb0_in⟩;set b_rest:=b.erase b0
         have hbr_ne:b_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hb0_in] at this;simp at this;omega
         have hbr_pos : ∀ x ∈ b_rest,0 < x:=fun x hx => hbpos x (mem_of_mem_erase hx)
         have hbr_sum:b_rest.sum=d - b0:=by
           have:=congrArg Multiset.sum (cons_erase hb0_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
         have hb0_lt:b0 < d:=by
           rcases exists_mem_of_ne_zero hbr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hbr_pos z hz;omega
         have hbr_card:b_rest.card=b.card - 1:=card_erase_of_mem hb0_in
         have hgd':(b_rest+{d - b0}).gcd * (b_rest.card+({d - b0}:Multiset ℕ).card - 1)≤ d - b0:=by
           have h1:b_rest.card * (b_rest+{d - b0}).gcd≤ b_rest.sum :=
             _h (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [card_singleton];rw [hbr_sum] at h1
           have:b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le:b_rest.card+(0:Multiset ℕ).card≤ d - b0:=by
           have:=_h (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_ad (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_as (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _a5 d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12:u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'':2+c'.card=n:=by simpa using hn'
           have hle'':2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne:c'≠ 0:=card_pos.mp (by omega)
           rcases _b7 hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
           have hb1_pos:0 < b1:=hb'pos b1 (by simp)
           have hb2_pos:0 < b2:=hb'pos b2 (by simp)
           have hb12_sum:b1+b2=d:=by simpa using hb'sum
           by_cases hlt_max:b1 < cmax
           · set c_er:=c'.erase cmax;set c2:=(cmax - b1)::ₘc_er
             have hc2_sum:c2.sum=d - b1:=by
               have:=congrArg Multiset.sum (cons_erase hcmax_in);rw [hc'sum,sum_cons] at this;simp only [c2,c_er,sum_cons];omega
             have hc2_pos : ∀ z ∈ c2,0 < z:=fun z hz => by
               rcases mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (mem_of_mem_erase h')
             have hc2_card:c2.card=c'.card:=by
               simp only [c2,card_cons,c_er,card_erase_of_mem hcmax_in,Nat.pred_eq_sub_one];omega
             have hgd2:({b2}+c2).gcd * (({b2}:Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
               have h1:c2.card * ({b2}+c2).gcd≤ c2.sum :=
                 _h (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [card_singleton];rw [hc2_sum] at h1
               have:1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att:({b2}:Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_h (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [card_singleton];omega
             have hatt:=_ad (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_as (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _aD hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
             have hcer_ne:c_er≠ 0:=by
               intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hx_in] at this;simp at this;omega
             have hcer_pos : ∀ z ∈ c_er,0 < z:=fun z hz => hc'pos z (mem_of_mem_erase hz)
             have hcer_sum:c_er.sum=d - x:=by
               have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,sum_cons] at this;dsimp only [c_er];omega
             have hcer_card:c_er.card=c'.card - 1:=card_erase_of_mem hx_in
             have hx_lt_b2:x < b2:=by
               by_contra hge
               have hxe:x=b2:=by have:=hx_le cmax hcmax_in;omega
               have hb1e:b1=b2:=by have:=hx_le cmax hcmax_in;omega
               have hcall : ∀ z ∈ c',z=b2:=fun z hz => by
                 have:=hx_le z hz;have:=hcmax_ge z hz;omega
               have hcs:c'.sum=c'.card * b2:=by
                 have h1:c'=Multiset.replicate c'.card b2:=Multiset.eq_replicate.mpr ⟨rfl,hcall⟩
                 conv_lhs => rw [h1];simp [smul_eq_mul]
               have hgcd_all:b2 ∣ ({b1,b2}+c').gcd:=Multiset.dvd_gcd.mpr (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl
                   · rw [hb1e]
                   · exact dvd_refl _
                 · rw [hcall z h])
               rw [hgcd'] at hgcd_all
               have hb2_1:b2=1:=by have:=Nat.le_of_dvd (by decide) hgcd_all;omega
               rw [hb2_1] at hb1e hcs hb12_sum hle';simp at hle' hcs hb12_sum;omega
             have hx_le_gap:x≤ d+2 - (2+c'.card) :=
               _aN (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _a5 d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_az hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_ad (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_az (_as (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_ap (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge:c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _h (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
               have hg1_dvd_sum:g1 ∣ d - x:=by
                 have h1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have h2:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:d - x=b1+(b2 - x):=by omega
                 rw [this];exact Nat.dvd_add h1 h2
               have hcer_eq_g1:d - x=c_er.card * g1:=by
                 rcases hg1_dvd_sum with ⟨q,hq⟩
                 have hq1:c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg1_ge) hg1_pos
                 have hq2:q < c_er.card+1:=by
                   have:g1 * q < g1 * (2+c_er.card - 1):=by rw [← hq];exact hgd1_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hqe:q=c_er.card:=by omega
                 rw [hq,hqe,mul_comm]
               have hall_g1 : ∀ z ∈ c_er,z=g1:=by
                 intro z hz;have hz_ge:g1≤ z:=Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                 by_contra hne
                 have hz_gt:g1+1≤ z:=by omega
                 have hrest:=_h (s:=c_er.erase z) (m:=g1)
                   (fun w hw => Nat.le_of_dvd (hcer_pos w (mem_of_mem_erase hw))
                     (hg1_dvd_cer w (mem_of_mem_erase hw)))
                 have hs:=congrArg Multiset.sum (cons_erase hz);have hc':=card_erase_of_mem hz;rw [hc',Nat.pred_eq_sub_one] at hrest;rw [hcer_sum,hcer_eq_g1,sum_cons] at hs
                 have:c_er.card * g1=(c_er.card - 1) * g1+g1:=by
                   have h1:1≤ c_er.card:=card_pos.mpr hcer_ne
                   conv_lhs => rw [(by omega:c_er.card=(c_er.card - 1)+1)]
                   rw [Nat.add_mul,one_mul]
                 omega
               have hg1_ndvd_x : ¬ g1 ∣ x:=by
                 intro hdx
                 have hdb1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2:g1 ∣ b2:=by
                   have:b2=(b2 - x)+x:=by omega
                   rw [this];exact Nat.dvd_add hdb2x hdx
                 have hall : ∀ z ∈ ({b1,b2}:Multiset ℕ)+c',g1 ∣ z:=by
                   intro z hz;rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl
                     · exact hdb1
                     · exact hdb2
                   · by_cases hzx:z=x
                     · rwa [hzx]
                     · exact hg1_dvd_cer z ((mem_erase_of_ne hzx).mpr h)
                 have h1:=Multiset.dvd_gcd.mpr hall;rw [hgcd'] at h1
                 have hg1_1:g1=1:=by have:=Nat.le_of_dvd (by decide) h1;omega
                 rw [hg1_1,one_mul] at hgd1_gt;omega
               have hx_lt_b1:x < b1:=by
                 rcases exists_mem_of_ne_zero hcer_ne with ⟨z0,hz0⟩;have hz0_eq:z0=g1:=hall_g1 z0 hz0;have hz0_in:z0 ∈ c':=mem_of_mem_erase hz0;have hle1:x≤ g1:=hz0_eq ▸ hx_le z0 hz0_in;have hne1:x≠ g1:=fun h => hg1_ndvd_x (h ▸ dvd_refl g1);have hle2:g1≤ b1:=le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max);omega
               set g2:=(({b2,b1 - x}:Multiset ℕ)+c_er).gcd
               have hgd2:g2 * (2+c_er.card - 1)≤ d - x:=by
                 by_contra h2
                 have h2_gt:d - x < g2 * (2+c_er.card - 1):=Nat.lt_of_not_le h2;have hg2_dvd_cer : ∀ z ∈ c_er,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
                 have hg2_ge:c_er.card * g2≤ d - x:=by
                   rw [← hcer_sum];exact _h (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum:g2 ∣ d - x:=by
                   have h1:g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2':g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have:d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos:0 < g2:=_ap (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl <;> omega
                   · exact hcer_pos z h)
                 have hq1:c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg2_ge) hg2_pos
                 have hq2:q < c_er.card+1:=by
                   have:g2 * q < g2 * (2+c_er.card - 1):=by rw [← hq];exact h2_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hcer_eq_g2:d - x=c_er.card * g2:=by rw [hq,(by omega:q=c_er.card),mul_comm]
                 have hg12:g1=g2:=Nat.eq_of_mul_eq_mul_left (card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                 have hdb2:g1 ∣ b2:=hg12 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:x=b2 - (b2 - x):=by omega
                 exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b2,b1 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum
                 (by change g2 * (({b2,b1 - x}:Multiset ℕ).card+c_er.card - 1)≤ d - x;simpa using hgd2)
               have hsub_s:=_az hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_ad (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_az (_as (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _az (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _aD hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _aD hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _b7 hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _b7 hb0 with ⟨yb,hyb_in,hyb_ge⟩
             have hnot_all_eq : ¬ (yc≤ xb∧yb≤ xc):=by
               rintro ⟨h1,h2⟩
               have hall : ∀ z ∈ b+c,z=xb:=by
                 intro z hz;rcases mem_add.mp hz with h | h
                 · have:=hxb_le z h;have:=hyb_ge z h;have:=hxc_le yc hyc_in;omega
                 · have:=hxc_le z h;have:=hyc_ge z h;have:=hxb_le yb hyb_in;omega
               have hgd_xb:xb ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
               rw [hgcd] at hgd_xb
               have hxb1:xb=1:=by
                 have:=hbpos xb hxb_in;have:=Nat.le_of_dvd (by decide) hgd_xb;omega
               have hbs:b.sum=b.card:=by
                 have h1':b=Multiset.replicate b.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs => rw [h1'];simp
               have hcs:c.sum=c.card:=by
                 have h1':c=Multiset.replicate c.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs => rw [h1'];simp
               omega
             by_cases hside:xb≤ xc∧xb < yc
             · rcases _aW hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _aN hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_ad (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_as (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _aW hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _aN hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_ad (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_az (_as (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_ap hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bY hg_pos hgb;have hdc:=_bY hg_pos hgc
   have hdg:g ∣ d:=by rw [← hbsum];exact ⟨(b.map (· / g)).sum,by rw [← hdb.2,mul_comm]⟩
   set b':=b.map (· / g)
   set c':=c.map (· / g)
   set d':=d / g
   have hb'sum:b'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,hbsum,Nat.div_mul_cancel hdg]
   have hc'sum:c'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
   have hg'_eq1:(b'+c').gcd=1:=by
     apply Nat.eq_one_of_dvd_one
     have hdvd_all : ∀ x ∈ b+c,g * (b'+c').gcd ∣ x:=by
       intro x hx;have hgx:g ∣ x:=gcd_dvd hx
       have hx_in:x / g ∈ b'+c':=by
         rcases mem_add.mp hx with h | h
         · exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5:g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
     have hpos':0 < (b'+c').gcd:=_ap (by simp [b',c',hb0]) (fun y hy => by
       rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
     have hle1:(b'+c').gcd≤ 1:=Nat.le_of_mul_le_mul_left (by simpa using h5:g * (b'+c').gcd≤ g * 1) hg_pos
     have heq1:(b'+c').gcd=1:=by omega
     rw [heq1]
   have hd'_pos:1≤ d':=Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
   have hle':b'.card+c'.card - 1≤ d':=by
     rw [Multiset.card_map,Multiset.card_map]
     have:g * (b.card+c.card - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
     exact Nat.le_of_mul_le_mul_left this hg_pos
   have ht':=h_gcd1 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',hb0]) (by simp [c',hc0])
     hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
   have hinf:=_cl hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _as (Nat.div_mul_cancel hdg) hinf

private def _I (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _bO {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_I d b c w v):_I d' b c w v:=by
 subst h;exact ht

private lemma _bQ {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_I d b c w v):_I d c b v w:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:x⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:y⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:z⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   intro i j;rcases htr i j with ⟨g,hg,hgi⟩;exact ⟨g,hsub hg,hgi⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,u,hxyz',htr',?_,?_,?_,?_,?_⟩
 · rw [_F,hfx,add_comm c.card b.card]
 · rw [_F,hfz]
 · rw [_F,hfy]
 · rw [_bK,hzu]
 · rw [_bK,hyu]

private lemma _bH {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hf3:3≤ b_rem.card+c_rem.card+1)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:1+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem) :
   _I d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hbr_ne:b_rem≠ 0:=by
   intro h0;subst h0;simp at hbsum;omega
 have hd_pos:1≤ d:=by omega
 have hgcd:(b_rem+((v - 1)::ₘc_rem)).gcd=1:=by
   apply _V;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl h1b)
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 have hmt:_a5 (d - 1) b_rem ((v - 1)::ₘc_rem):=by
   apply _W (b_rem.card+((v - 1)::ₘc_rem).card) rfl hbr_ne
     (by simp) hbr_pos
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · omega
   · simp only [sum_cons];omega
   · rw [hgcd,one_mul,hcard_sub];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _a (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _b hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _b hxu₁,hgoL,hcard_sub]
 have hlift:=_aT hxyz₀ htr₀ u₁;rcases hlift with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_i x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_i x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_i x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card} :=
         _N _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_i y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_r]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _i z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _i z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _i z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_N _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _bO hdim
 refine ⟨_i x₀ * swap (y₀ u₁).succ 0,_i y₀,swap u₁.succ 0 * _i z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _bd {d w v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hv2:2≤ v)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:w+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem)
   (hall1 : ∀ x ∈ b_rem,x=1) :
   _I d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 have hgcd:((w::ₘb_rem)+(v::ₘc_rem)).gcd=1:=by
   apply _V;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h1b))
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_eq:(w::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 have hmt:_a5 d (w::ₘb_rem) (v::ₘc_rem):=by
   apply _W ((w::ₘb_rem).card+(v::ₘc_rem).card) rfl
     (by simp) (by simp)
   · intro x hx;rcases mem_cons.mp hx with rfl | hxb
     · omega
     · exact hbr_pos x hxb
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · simp only [sum_cons];exact hbsum
   · simp only [sum_cons];exact hcsum
   · rw [hgcd,one_mul,hcard_eq];exact hle
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩;rcases _a (hfz ▸ mem_cons_self v c_rem) with ⟨u₀,hu₀⟩
 have hex : ∃ u:Fin d,z.SameCycle u₀ u∧oL y u=w:=by
   by_contra hnone
   push Not at hnone
   have hy_fix : ∀ u:Fin d,z.SameCycle u₀ u→ y u=u:=by
     intro u hsc;have hmem:oL y u ∈ w::ₘb_rem:=hfy ▸ _a6 y u;rcases mem_cons.mp hmem with heq | hbr
     · exact absurd heq (hnone u hsc)
     · exact (_u y u).mp (hall1 _ hbr)

   let K:Subgroup (Perm (Fin d)):={
     carrier:={ g | ∀ u,z.SameCycle u₀ u↔z.SameCycle u₀ (g u) }
     mul_mem':=fun ha hb u => (hb u).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha u => by have:=(ha (a⁻¹ u)).symm;simpa using this
   }
   have hleK:Subgroup.closure ({y,z}:Set (Perm (Fin d)))≤ K:=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg
     · rw [hg];intro u;constructor
       · intro hsc;rw [hy_fix u hsc];exact hsc
       · intro hsc;have hyu_fix:=hy_fix (y u) hsc;have:y u=u:=y.injective hyu_fix
         rwa [this] at hsc
     · rw [hg];intro u;constructor
       · intro hsc;exact hsc.trans ⟨1,by simp⟩
       · intro hsc;exact hsc.trans ⟨-1,by simp⟩
   rcases _a (hfy ▸ mem_cons_self w b_rem) with ⟨ew,hew⟩;rcases ((_x hxyz).mp htr) u₀ ew with ⟨g,hg,hge⟩;have hsc_ew:z.SameCycle u₀ ew:=hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀);have h1_ew:oL y ew=1:=(_u y ew).mpr (hy_fix ew hsc_ew);omega
 rcases hex with ⟨u,hsc,hyu⟩
 exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,by rw [← _b hsc,hu₀]⟩

private lemma _bP {d : ℕ} {b_rem c_rem:Multiset ℕ}
   (hf4:4≤ b_rem.card+c_rem.card+1)
   (hcr_ne:c_rem≠ 0) (h1b:1 ∈ b_rem)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:2+b_rem.sum=d) (hcsum:2+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) :
   _I d (2::ₘb_rem) (2::ₘc_rem) 2 2:=by
 let b_sub:=b_rem.erase 1;have hb_eq:1::ₘb_sub=b_rem:=cons_erase h1b
 have hb_card:b_sub.card+1=b_rem.card:=by
   have:=congrArg Multiset.card hb_eq;simp only [card_cons] at this;omega
 have hb_sum:1+b_sub.sum=b_rem.sum:=by
   have:=congrArg Multiset.sum hb_eq;simp only [sum_cons] at this;omega
 have hgcd:((1::ₘb_sub)+c_rem).gcd=1 :=
   _V (mem_add.mpr (Or.inl (mem_cons_self 1 b_sub)))
 have hcard0:(1::ₘb_sub).card+c_rem.card - 1=b_rem.card+c_rem.card - 1:=by
   simp only [card_cons];omega
 have hmt:_a5 (d - 2) (1::ₘb_sub) c_rem:=by
   apply _W ((1::ₘb_sub).card+c_rem.card) rfl
     (by simp) hcr_ne
   · intro x hx;exact hbr_pos x (hb_eq ▸ hx)
   · exact hcr_pos
   · rw [hb_eq];omega
   · omega
   · rw [hgcd,one_mul,hcard0];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,hyf₀,_⟩;rcases _a (hfy₀ ▸ mem_cons_self 1 b_sub) with ⟨u₀,hu₀⟩;rcases hyf₀ u₀ with ⟨u₁,hyu₁,hxu₁⟩
 have hoL_y1:oL y₀ u₁ = 1:=by rw [← _b hyu₁,hu₀]
 have hy1_fix:y₀ u₁ = u₁ := (_u y₀ u₁).mp hoL_y1
 have hoL_x1:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card - 1:=by
   rw [← _b hxu₁,hgoL,hcard0]

 have hW:=_by hxyz₀ htr₀ u₁;rcases hW with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,_,_,_⟩;let x₁ := _i x₀ * swap (y₀ u₁).succ 0;let y₁ := _i y₀ * swap u₁.succ 0;let z₁ := _i z₀
 have hfx₁_eq:fullCycleType x₁ =
     (b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   change fullCycleType x₁ + {oL x₀ (y₀ u₁)}=fullCycleType x₀ + {oL x₀ (y₀ u₁)+1} at hfx₁;rw [hoL_x1,hfx₀,hcard0] at hfx₁
   have hrep:d - 2 - (b_rem.card+c_rem.card - 1)=d - (b_rem.card+c_rem.card+1):=by omega
   have hinc:b_rem.card+c_rem.card - 1+1=b_rem.card+c_rem.card:=by omega
   rw [hrep,hinc] at hfx₁
   have hcancel:fullCycleType x₁ + {b_rem.card+c_rem.card - 1} =
       ((b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card - 1}:=by
     calc fullCycleType x₁ + {b_rem.card+c_rem.card - 1}
         = ((b_rem.card+c_rem.card - 1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=hfx₁
       _=((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card - 1}:=_N _ _ _
   exact add_right_cancel hcancel
 have hfy₁_eq:fullCycleType y₁ = 2::ₘb_sub:=by
   change fullCycleType y₁ + {oL y₀ u₁}=fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁;rw [hoL_y1,hfy₀] at hfy₁
   have hcancel:fullCycleType y₁ + {1}=(2::ₘb_sub)+{1}:=by
     calc fullCycleType y₁ + {1}=(1::ₘb_sub)+{2}:=hfy₁
       _=(2::ₘb_sub)+{1}:=_N _ _ _
   exact add_right_cancel hcancel
 have hfz₁_eq:fullCycleType z₁ = 1::ₘc_rem:=by
   change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁;rw [hfz₁,hfz₀,_r]
 have hy1_apply0:y₁ 0=u₁.succ:=by
   simp only [y₁,Perm.mul_apply,swap_apply_right,_A,hy1_fix]
 have hoL_x1_y10:oL x₁ (y₁ 0)=b_rem.card+c_rem.card:=by
   rw [hy1_apply0]
   have hx1_eq:x₁ = _i x₀ * swap u₁.succ 0:=by simp only [x₁,hy1_fix]
   rw [hx1_eq,_M (_i x₀) (_e x₀ u₁),
     _y,_T]
   rw [hy1_fix] at hoL_x1;omega

 have hB:=_aT hxyz₁ htr₁ 0;rcases hB with ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_,_,_,_,hz2_same,hy2_pres⟩;let x₂ := _i x₁ * swap (y₁ 0).succ 0;let y₂ := _i y₁;let z₂ := swap (0:Fin (d - 2+1)).succ 0 * _i z₁
 have hfx₂_eq:fullCycleType x₂ =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   change fullCycleType x₂ + {oL x₁ (y₁ 0)}=fullCycleType x₁ + {oL x₁ (y₁ 0)+1} at hfx₂;rw [hoL_x1_y10,hfx₁_eq] at hfx₂
   have hcancel:fullCycleType x₂ + {b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType x₂ + {b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₂
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_N _ _ _
   exact add_right_cancel hcancel
 have hfy₂_eq:fullCycleType y₂ = 2::ₘb_rem:=by
   change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂;rw [hfy₂,hfy₁_eq,← hb_eq,_r,cons_swap]
 have hfz₂_eq:fullCycleType z₂ = 2::ₘc_rem:=by
   change fullCycleType z₂ + {oL z₁ 0}=fullCycleType z₁ + {oL z₁ 0+1} at hfz₂;rw [hz1_0,hfz₁_eq] at hfz₂
   have hcancel:fullCycleType z₂ + {1}=(2::ₘc_rem)+{1}:=by
     calc fullCycleType z₂ + {1}=(1::ₘc_rem)+{2}:=hfz₂
       _=(2::ₘc_rem)+{1}:=_N _ _ _
   exact add_right_cancel hcancel
 have hoL_y2:oL y₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hy2_pres 0).1;rw [this,hy1_0,hoL_y1]
 have hoL_z2:oL z₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hz2_same 0 (SameCycle.refl z₁ 0)).1;rw [this,hz1_0]
 have hdim:d - 2+1+1=d:=by omega
 apply _bO hdim;refine ⟨x₂,y₂,z₂,(0:Fin (d - 2+1)).succ,hxyz₂,htr₂,?_,hfy₂_eq,hfz₂_eq,hoL_y2,hoL_z2⟩
 have hcard_eq:(2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 2+1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx₂_eq

private lemma _ah :
   ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem:Multiset ℕ},
   3≤ b_rem.card+c_rem.card+1 →
   1≤ w→ 1≤ v→ 3≤ w+v →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c_rem,0 < y) →
   w+b_rem.sum=d→ v+c_rem.sum=d →
   b_rem.card+c_rem.card+1≤ d →
   (1 ∈ b_rem∨1 ∈ c_rem) →
   _I d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hw_one:w=1
   · subst hw_one
     exact _bH (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hv_one:v=1
   · subst hv_one
     exact _bQ (_bH (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm)
   have hw2:2≤ w:=by omega
   have hv2:2≤ v:=by omega
   by_cases hall_b : ∀ x ∈ b_rem,x=1
   · exact _bd hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
   by_cases hall_c : ∀ y ∈ c_rem,y=1
   · exact _bQ (_bd hv2 hw2 hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm hall_c)
   push Not at hall_b hall_c;rcases hall_b with ⟨x_big,hx_big_mem,hx_big_ne1⟩;rcases hall_c with ⟨y_big,hy_big_mem,hy_big_ne1⟩
   have hx_big2:2≤ x_big:=by have:=hbr_pos x_big hx_big_mem;omega
   have hy_big2:2≤ y_big:=by have:=hcr_pos y_big hy_big_mem;omega
   have hbr_ne:b_rem≠ 0:=_S hx_big_mem;have hcr_ne:c_rem≠ 0:=_S hy_big_mem

   have hf4:4≤ b_rem.card+c_rem.card+1:=by
     rcases h1 with h1b | h1c
     · have hne:x_big≠ 1:=by omega
       have hmem2:x_big ∈ b_rem.erase 1:=(mem_erase_of_ne hne).mpr hx_big_mem
       have hcb:2≤ b_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1b);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_S hmem2);omega
       have hcc:1≤ c_rem.card:=card_pos.mpr hcr_ne;omega
     · have hne:y_big≠ 1:=by omega
       have hmem2:y_big ∈ c_rem.erase 1:=(mem_erase_of_ne hne).mpr hy_big_mem
       have hcc:2≤ c_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1c);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_S hmem2);omega
       have hcb:1≤ b_rem.card:=card_pos.mpr hbr_ne;omega
   by_cases hs_pos:b_rem.card+c_rem.card+1 < d
   ·
     by_cases hwv5:5≤ w+v
     ·
       have hprev:_I (d - 1) ((w - 1)::ₘb_rem) ((v - 1)::ₘc_rem) (w - 1) (v - 1) :=
         ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
           (by omega) (by omega) (by omega) h1
       rcases hprev with ⟨x₀,y₀,z₀,u₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀⟩;have hA:=_bX hxyz₀ htr₀ u₀;rcases hA with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,hy1_same,_,hz1_same⟩
       have hcard0:((w - 1)::ₘb_rem).card+((v - 1)::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hcard1:(w::ₘb_rem).card+(v::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hfx_eq:fullCycleType (swap u₀.succ 0 * _i x₀ * swap u₀.succ 0) =
           (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
         rw [hfx₁,hfx₀,hcard0]
         have hrep:d - (b_rem.card+c_rem.card+1)=(d - 1 - (b_rem.card+c_rem.card+1))+1:=by omega
         rw [hrep,replicate_add,Multiset.replicate_one,cons_add]
       have hfy_eq:fullCycleType (swap u₀.succ 0 * _i y₀)=w::ₘb_rem:=by
         rw [hyu₀,hfy₀,show w - 1+1=w by omega] at hfy₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _i y₀)+{w - 1}=(w::ₘb_rem)+{w - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _i y₀)+{w - 1}
               = ((w - 1)::ₘb_rem)+{w}:=hfy₁
             _=(w::ₘb_rem)+{w - 1}:=_N _ _ _
         exact add_right_cancel hcancel
       have hfz_eq:fullCycleType (_i z₀ * swap u₀.succ 0)=v::ₘc_rem:=by
         rw [hzu₀,hfz₀,show v - 1+1=v by omega] at hfz₁
         have hcancel:fullCycleType (_i z₀ * swap u₀.succ 0)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
           calc fullCycleType (_i z₀ * swap u₀.succ 0)+{v - 1}
               = ((v - 1)::ₘc_rem)+{v}:=hfz₁
             _=(v::ₘc_rem)+{v - 1}:=_N _ _ _
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _bO hdim
       refine ⟨swap u₀.succ 0 * _i x₀ * swap u₀.succ 0,swap u₀.succ 0 * _i y₀,
         _i z₀ * swap u₀.succ 0,u₀.succ,hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · rw [hcard1,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
         exact hfx_eq
       · have:=(hy1_same u₀ (SameCycle.refl y₀ u₀)).1;rw [this,hyu₀];omega
       · have:=(hz1_same u₀ (SameCycle.refl z₀ u₀)).1;rw [this,hzu₀];omega
     ·
       have hw_eq2:w=2:=by omega
       have hv_eq2:v=2:=by omega
       subst hw_eq2;subst hv_eq2;rcases h1 with h1b | h1c
       · exact _bP hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
       · exact _bQ (_bP (by omega) hbr_ne h1c hcr_pos hbr_pos
           hcsum hbsum (by omega))
   ·
     have hdf:d=b_rem.card+c_rem.card+1:=by omega

     have hpeel_left : ∀ {w' v' : ℕ} {br cr:Multiset ℕ},
         2≤ w'→ 2≤ v'→ 4≤ br.card+cr.card+1 →
         d=br.card+cr.card+1 →
         (∀ x ∈ br,0 < x)→ (∀ y ∈ cr,0 < y) →
         w'+br.sum=d→ v'+cr.sum=d →
         1 ∈ br→ (∃ y ∈ cr,2≤ y) →
         _I d (w'::ₘbr) (v'::ₘcr) w' v':=by
       intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb,hyb_mem,hyb2⟩;let br_sub:=br.erase 1;let cr_sub:=(yb - 1)::ₘ(cr.erase yb);have hbr_eq:1::ₘbr_sub=br:=cons_erase h1br;have hcr_eq:yb::ₘ(cr.erase yb)=cr:=cons_erase hyb_mem
       have hbr_card:br_sub.card+1=br.card:=by
         have:=congrArg Multiset.card hbr_eq;simp only [card_cons] at this;omega
       have hcr_card:cr_sub.card=cr.card:=by
         have:=congrArg Multiset.card hcr_eq;simp only [cr_sub,card_cons] at this ⊢;omega
       have hbr_sum:1+br_sub.sum=br.sum:=by
         have:=congrArg Multiset.sum hbr_eq;simp only [sum_cons] at this;omega
       have hcr_sum:cr_sub.sum+1=cr.sum:=by
         have:=congrArg Multiset.sum hcr_eq;simp only [cr_sub,sum_cons] at this ⊢;omega

       have h1_sub:1 ∈ br_sub∨1 ∈ cr_sub:=by
         by_contra hno1
         push Not at hno1
         have hge2_sum : ∀ {s:Multiset ℕ},(∀ x ∈ s,2≤ x)→ 2 * s.card≤ s.sum:=by
           intro s hs
           induction s using induction_on with
           | empty => simp
           | cons a t iht =>
             simp only [card_cons,sum_cons];have ha:=hs a (mem_cons_self _ _);have ht:=iht (fun x hx => hs x (mem_cons_of_mem hx));omega
         have hsb2:2 * br_sub.card≤ br_sub.sum:=hge2_sum (fun x hx => by
           have hxp:=hbr' x (mem_of_mem_erase hx);have hx1:x≠ 1:=fun h => hno1.1 (h ▸ hx)
           omega)
         have hsc2:2 * cr_sub.card≤ cr_sub.sum:=hge2_sum (fun y hy => by
           have hyp:0 < y:=by
             rcases mem_cons.mp hy with rfl | hy2
             · omega
             · exact hcr' y (mem_of_mem_erase hy2)
           have hy1:y≠ 1:=fun h => hno1.2 (h ▸ hy)
           omega)
         omega
       have hprev:_I (d - 1) (w'::ₘbr_sub) (v'::ₘcr_sub) w' v':=by
         apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
         · intro x hx;exact hbr' x (mem_of_mem_erase hx)
         · intro y hy;rcases mem_cons.mp hy with rfl | hy2
           · omega
           · exact hcr' y (mem_of_mem_erase hy2)
         · omega
         · omega
         · omega
         · exact h1_sub
       rcases hprev with ⟨x₀,y₀,z₀,u_edge,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu,hzu⟩
       have hcard0:(w'::ₘbr_sub).card+(v'::ₘcr_sub).card - 1=d - 1:=by
         simp only [card_cons];omega
       have hfx0_sing:fullCycleType x₀ = {d - 1}:=by
         rw [hfx₀,hcard0,Nat.sub_self,replicate_zero];rfl
       have hfz0_form:fullCycleType z₀ = oL z₀ u_edge::ₘ(yb - 1)::ₘ(cr.erase yb):=by
         rw [hzu,hfz₀]
       rcases _E z₀ u_edge hfz0_form with ⟨u₀,hnot_sc,hu₀⟩;have hoL_x0:oL x₀ (y₀ u₀)=d - 1:=_v hfx0_sing (y₀ u₀);have hB:=_aT hxyz₀ htr₀ u₀;rcases hB with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,_,_,hz1_other,_,hy1_pres⟩
       have hfx_eq:fullCycleType (_i x₀ * swap (y₀ u₀).succ 0)={d}:=by
         rw [hoL_x0,hfx0_sing] at hfx₁
         have hinc:d - 1+1=d:=by omega
         have hcancel:fullCycleType (_i x₀ * swap (y₀ u₀).succ 0)+{d - 1}={d}+{d - 1}:=by
           calc fullCycleType (_i x₀ * swap (y₀ u₀).succ 0)+{d - 1}
               = {d - 1}+{d - 1+1}:=hfx₁
             _={d}+{d - 1}:=by rw [hinc,add_comm]
         exact add_right_cancel hcancel
       have hfy_eq:fullCycleType (_i y₀)=w'::ₘbr:=by
         rw [hfy₁,hfy₀,← hbr_eq,_r,cons_swap]
       have hfz_eq:fullCycleType (swap u₀.succ 0 * _i z₀)=v'::ₘcr:=by
         rw [hu₀,hfz₀,show yb - 1+1=yb by omega] at hfz₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _i z₀)+{yb - 1} =
             (v'::ₘcr)+{yb - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _i z₀)+{yb - 1}
               = (v'::ₘ(yb - 1)::ₘcr.erase yb)+{yb}:=hfz₁
             _=v'::ₘ(((yb - 1)::ₘcr.erase yb)+{yb}):=by rw [cons_add]
             _=v'::ₘ((yb::ₘcr.erase yb)+{yb - 1}):=by rw [_N]
             _=(v'::ₘcr)+{yb - 1}:=by rw [hcr_eq,cons_add]
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _bO hdim
       refine ⟨_i x₀ * swap (y₀ u₀).succ 0,_i y₀,swap u₀.succ 0 * _i z₀,u_edge.succ,
         hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · have hcard1:(w'::ₘbr).card+(v'::ₘcr).card - 1=d:=by
           simp only [card_cons];omega
         rw [hcard1,show d - 1+1 - d=0 by omega,replicate_zero];exact hfx_eq
       · rw [(hy1_pres u_edge).1,hyu]
       · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1,hzu]
     rcases h1 with h1b | h1c
     · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big,hy_big_mem,hy_big2⟩
     · exact _bQ (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
         hcsum hbsum h1c ⟨x_big,hx_big_mem,hx_big2⟩)

private def _s {d : ℕ}:List (List (Fin d))→ Perm (Fin d)
 | [] => 1
 | l :: ls => l.formPerm * _s ls

private lemma _c6 {d : ℕ} (L:List (List (Fin d))) (x:Fin d)
   (hne:_s L x≠ x) : ∃ l ∈ L,x ∈ l:=by
 induction L with
 | nil => simp [_s] at hne
 | cons l ls ih =>
   by_cases hls:_s ls x=x
   · refine ⟨l,by simp,?_⟩
     by_contra hnot
     have hl:l.formPerm x≠ x:=by
       simpa [_s,Perm.mul_apply,hls] using hne
     exact hl (List.formPerm_apply_of_notMem hnot)
   · rcases ih hls with ⟨l',hl',hxl'⟩;exact ⟨l',List.mem_cons_of_mem _ hl',hxl'⟩

private lemma _D {d : ℕ} (L:List (List (Fin d)))
   (hnodup : ∀ l ∈ L,l.Nodup) (hlen : ∀ l ∈ L,2≤ l.length)
   (hdisj:L.Pairwise (fun l1 l2 => ∀ x ∈ l1,x ∉ l2)) :
   (_s L).cycleType=(L.map List.length:Multiset ℕ):=by
 induction L with
 | nil => simp [_s]
 | cons l ls ih =>
   rw [List.pairwise_cons] at hdisj
   have hl_nd:l.Nodup:=hnodup l (by simp)
   have hl_len:2≤ l.length:=hlen l (by simp)
   have hdisj_perm:Equiv.Perm.Disjoint l.formPerm (_s ls):=by
     intro x
     by_cases hx:x ∈ l
     · right;by_contra hne;rcases _c6 ls x hne with ⟨l',hl',hxl'⟩;exact hdisj.1 l' hl' x hx hxl'
     · left;exact List.formPerm_apply_of_notMem hx
   have hcyc:l.formPerm.cycleType={l.length}:=by
     have hc:=(List.isCycle_formPerm hl_nd hl_len).cycleType
     have hcard:l.formPerm.support.card=l.length:=by
       rw [List.support_formPerm_of_nodup l hl_nd
         (by intro x hx;have:=congrArg List.length hx;simp at this;omega)]
       exact List.toFinset_card_of_nodup hl_nd
     rw [hc,hcard]
   have hih:=ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
     (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
   simp only [_s,hdisj_perm.cycleType_mul,hcyc,hih,List.map_cons,
     singleton_add]
   rfl

private lemma _aL {d : ℕ} {x y z:Perm (Fin d)}
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   {u v:Fin d} (hny : ¬ y.SameCycle u v) (hnz : ¬ z.SameCycle u v) :
   let t:=swap u v;let y':=y * t;let z':=t * z
   x * y' * z'=1∧Transitive x y' z' ∧
   fullCycleType y'+{oL y u,oL y v}=fullCycleType y+{oL y u+oL y v} ∧
   fullCycleType z'+{oL z u,oL z v}=fullCycleType z+{oL z u+oL z v}:=by
 intro t y' z'
 have hxyz':x * y' * z'=1:=by
   calc x * (y * t) * (t * z)=x * y * (t * t) * z:=by group
     _=x * y * z:=by simp [t]
     _=1:=hxyz
 have htr':Transitive x y' z':=by
   rw [_x hxyz'];have htr_yz:=(_x hxyz).mp htr;let G':=Subgroup.closure ({y',z'}:Set (Perm (Fin d)))
   have hy':y' ∈ G':=subset_closure (by simp)
   have hz':z' ∈ G':=subset_closure (by simp)
   have hstep_y : ∀ a b:Fin d,y.SameCycle a b→ ∃ g ∈ G',g a=b:=by
     intro a b hab
     have hsc:y'.SameCycle a b:=by
       by_cases ha1:y.SameCycle u a
       · have hb1:y.SameCycle u b:=ha1.trans hab;have h1:=(_f y hny a).mpr (Or.inl ha1);have h2:=(_f y hny b).mpr (Or.inl hb1);exact h1.symm.trans h2
       · by_cases ha2:y.SameCycle v a
         · have hb2:y.SameCycle v b:=ha2.trans hab;have h1:=(_f y hny a).mpr (Or.inr ha2);have h2:=(_f y hny b).mpr (Or.inr hb2);exact h1.symm.trans h2
         · exact (_X y ha1 ha2).mpr hab
     rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G' hy' k,hk⟩
   have hstep_z : ∀ a b:Fin d,z.SameCycle a b→ ∃ g ∈ G',g a=b:=by
     intro a b hab
     have hsc:z'.SameCycle a b:=by
       by_cases ha1:z.SameCycle u a
       · have hb1:z.SameCycle u b:=ha1.trans hab;have h1:=(_p z hnz a).mpr (Or.inl ha1);have h2:=(_p z hnz b).mpr (Or.inl hb1);exact h1.symm.trans h2
       · by_cases ha2:z.SameCycle v a
         · have hb2:z.SameCycle v b:=ha2.trans hab;have h1:=(_p z hnz a).mpr (Or.inr ha2);have h2:=(_p z hnz b).mpr (Or.inr hb2);exact h1.symm.trans h2
         · exact (_am z ha1 ha2).mpr hab
     rcases hsc with ⟨k,hk⟩;exact ⟨z' ^ k,zpow_mem G' hz' k,hk⟩
   intro i j;rcases htr_yz i j with ⟨g0,hg0,rfl⟩
   induction hg0 using closure_induction generalizing i with
   | mem s hs =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl
     · exact hstep_y i (s i) ⟨1,by simp⟩
     · exact hstep_z i (s i) ⟨1,by simp⟩
   | one => exact ⟨1,G'.one_mem,rfl⟩
   | mul f1 f2 _ _ ih1 ih2 =>
     rcases ih2 i with ⟨g2,hg2,heq2⟩;rcases ih1 (f2 i) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,G'.mul_mem hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv f _ ih =>
     rcases ih (f⁻¹ i) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,G'.inv_mem hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 exact ⟨hxyz',htr',_m y hny,_a1 z hnz⟩

private def _aF (d f : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ x y z:Perm (Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=f::ₘMultiset.replicate (d - f) 1 ∧
   fullCycleType y=b∧fullCycleType z=c

private lemma _R {d d' f f' : ℕ} {b c:Multiset ℕ}
   (hd:d=d') (hf:f=f') (hr:_aF d f b c):_aF d' f' b c:=by
 subst hd;subst hf;exact hr

private lemma _bc {d f : ℕ} {b c:Multiset ℕ} (hr:_aF d f b c):_aF d f c b:=by
 rcases hr with ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩
 rcases _aI ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩ with
   ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩
 exact ⟨x',y',z',hxyz',htr',hfx',hfy',hfz'⟩

private lemma _ac {d : ℕ} {b c:Multiset ℕ}
   (ht:_a5 d b c):_aF d (b.card+c.card - 1) b c:=by
 rcases ht with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩;exact ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩

private lemma _b6 {d f : ℕ} {x:Perm (Fin d)} {g:Fin d}
   (hf2:2≤ f)
   (hfx:fullCycleType x=f::ₘMultiset.replicate (d - f) 1)
   (hg:oL x g=f) (w:Fin d) (hn : ¬ x.SameCycle g w):x w=w:=by
 have hct_eq:x.cycleType={f}:=by
   have h1:=congrArg (Multiset.filter (2≤ ·)) hfx
   have hlhs:(fullCycleType x).filter (2≤ ·)=x.cycleType:=by
     simp only [fullCycleType,Multiset.filter_add]
     have hf1:x.cycleType.filter (2≤ ·)=x.cycleType :=
       Multiset.filter_eq_self.mpr (fun m hm => two_le_of_mem_cycleType hm)
     have hf2':(Multiset.replicate (d - x.cycleType.sum) 1).filter (2≤ ·)=0:=by
       ext m;simp only [count_filter,count_replicate,Multiset.count_zero]
       split_ifs <;> omega
     rw [hf1,hf2',add_zero]
   have hrhs:(f::ₘMultiset.replicate (d - f) 1).filter (2≤ ·)={f}:=by
     rw [filter_cons_of_pos _ hf2]
     have hf2':(Multiset.replicate (d - f) 1).filter (2≤ ·)=0:=by
       ext m;simp only [count_filter,count_replicate,Multiset.count_zero]
       split_ifs <;> omega
     rw [hf2'];rfl
   rw [hlhs,hrhs] at h1;exact h1
 have hsupp_card:x.support.card=f:=by
   rw [← Perm.sum_cycleType,hct_eq];simp
 have hsub:_C x g ⊆ x.support:=by
   intro v hv;rw [Perm.mem_support];intro hvfix;have hsc:x.SameCycle g v:=_k.mp hv;have hov:oL x v=1:=(_u x v).mpr hvfix;have:=_b hsc;omega
 have horb_eq:_C x g=x.support :=
   eq_of_subset_of_card_le hsub (by rw [hsupp_card];exact le_of_eq hg.symm)
 by_contra hne
 have hw_supp:w ∈ x.support:=Perm.mem_support.mpr hne;rw [← horb_eq,_k] at hw_supp;exact hn hw_supp

private lemma _b0 {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 have hle:=_aO p;simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];omega

private lemma _bh {d : ℕ} (p:Perm (Fin d)) : ∀ m ∈ fullCycleType p,0 < m:=by
 intro m hm;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h | ⟨_,rfl⟩
 · have:=two_le_of_mem_cycleType h;omega
 · omega

private lemma _cf {d f : ℕ} {x y z:Perm (Fin d)} {g:Fin d}
   (hxyz:x * y * z=1) (htr:Transitive x y z) (hf2:2≤ f)
   (hfx:fullCycleType x=f::ₘMultiset.replicate (d - f) 1)
   (hg:oL x g=f) (hy2:2≤ (fullCycleType y).card) (u:Fin d) :
   ∃ e:Fin d,y.SameCycle u e∧x.SameCycle g (y e):=by
 by_contra hnone
 push Not at hnone
 have hzinv:z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hzy : ∀ e:Fin d,y.SameCycle u e→ z⁻¹ e=y e:=by
   intro e he;have hfix:x (y e)=y e:=_b6 hf2 hfx hg (y e) (hnone e he);rw [hzinv,Perm.mul_apply,hfix]
 have hy_inv : ∀ a:Fin d,a ∈ _C y u↔y a ∈ _C y u:=by
   intro a;simp only [_k]
   exact ⟨fun h => h.trans ⟨1,rfl⟩,fun h => h.trans ⟨-1,by simp⟩⟩
 have hzin_sub:(_C y u).image (⇑z⁻¹) ⊆ _C y u:=by
   intro b hb;rcases mem_image.mp hb with ⟨a,ha,rfl⟩;rw [hzy a (_k.mp ha)];exact (hy_inv a).mp ha
 have hzin_eq:(_C y u).image (⇑z⁻¹)=_C y u :=
   eq_of_subset_of_card_le hzin_sub (by rw [card_image_of_injective _ z⁻¹.injective])
 have hz_inv : ∀ a:Fin d,a ∈ _C y u↔z a ∈ _C y u:=by
   intro a;constructor
   · intro ha;have ha':a ∈ (_C y u).image (⇑z⁻¹):=hzin_eq.symm ▸ ha;rcases mem_image.mp ha' with ⟨b,hb,hba⟩
     have hzb:z a=b:=by rw [← hba,_w z]
     rw [hzb];exact hb
   · intro hza;have h1:z⁻¹ (z a) ∈ (_C y u).image (⇑z⁻¹):=Finset.mem_image_of_mem (⇑z⁻¹) hza;rw [_U z,hzin_eq] at h1;exact h1
 have hall : ∀ v:Fin d,v ∈ _C y u:=by
   intro v;rcases (_x hxyz).mp htr u v with ⟨p,hp,rfl⟩
   have hpres : ∀ a:Fin d,a ∈ _C y u→ p a ∈ _C y u:=by
     induction hp using closure_induction with
     | mem s hs =>
       intro a ha;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl
       · exact (hy_inv a).mp ha
       · exact (hz_inv a).mp ha
     | one => intro a ha;exact ha
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a ha;rw [Perm.mul_apply];exact ih1 (f2 a) (ih2 a ha)
     | inv f _ ih =>
       intro a ha
       have himg:(_C y u).image (⇑f)=_C y u :=
         eq_of_subset_of_card_le
           (fun b hb => by rcases mem_image.mp hb with ⟨c,hc,rfl⟩;exact ih c hc)
           (by rw [card_image_of_injective _ f.injective])
       have ha':a ∈ (_C y u).image (⇑f):=himg.symm ▸ ha;rcases mem_image.mp ha' with ⟨c,hc,hca⟩
       have hfc:f⁻¹ a=c:=by rw [← hca,_U f]
       rw [hfc];exact hc
   exact hpres u (_aV y u)
 have hoL_d:oL y u=d:=by
   have huniv:_C y u=Finset.univ:=Finset.eq_univ_iff_forall.mpr hall;simp [oL,huniv]
 have hd_mem:d ∈ fullCycleType y:=by
   have hmem:=_a6 y u;rw [hoL_d] at hmem;exact hmem
 obtain ⟨rest,hrest⟩:=exists_cons_of_mem hd_mem;have hsum:(d::ₘrest).sum=d:=hrest ▸ _b0 y;rw [sum_cons] at hsum
 have hrest0:rest=0:=by
   by_contra hne
   rcases exists_mem_of_ne_zero hne with ⟨m,hm⟩
   have hm_pos:0 < m:=_bh y m (by rw [hrest];exact mem_cons_of_mem hm)
   have hm_le:m≤ rest.sum:=le_sum_of_mem hm;omega
 have hcard1:(fullCycleType y).card=1:=by rw [hrest,hrest0];simp
 omega

private lemma _a9 {d : ℕ} [NeZero d] {x y z:Perm (Fin d)}
   (hpow : ∀ k:Fin d,(x ^ k.val) 0=k):Transitive x y z:=by
 let G:=Subgroup.closure ({x,y,z}:Set (Perm (Fin d)))
 have hx:x ∈ G:=subset_closure (by simp)
 intro i j;refine ⟨x ^ j.val * (x ^ i.val)⁻¹,G.mul_mem (G.pow_mem hx j.val) (G.inv_mem (G.pow_mem hx i.val)),?_⟩;rw [Perm.mul_apply]
 have hinv:(x ^ i.val)⁻¹ i=0:=by
   calc (x ^ i.val)⁻¹ i=(x ^ i.val)⁻¹ ((x ^ i.val) 0):=by rw [hpow i]
     _=0:=_U (x ^ i.val) 0
 rw [hinv,hpow j]

private lemma _a4 {d : ℕ} {p:Perm (Fin d)} {u:Fin d}
   (hne:p u≠ u) (h2:p (p u)=u):oL p u=2:=by
 have horb:_C p u={u,p u}:=by
   ext v
   simp only [_k,mem_insert,mem_singleton];constructor
   · rintro ⟨k,rfl⟩
     have haux : ∀ m : ℤ,(p ^ m) u=u∨(p ^ m) u=p u:=by
       intro m;have hpi:p⁻¹ u=p u:=(Perm.inv_eq_iff_eq).mpr h2.symm
       induction m using Int.induction_on with
       | zero => exact Or.inl rfl
       | succ n ih =>
         rw [add_comm,zpow_add,zpow_one,Perm.mul_apply]
         rcases ih with h | h <;> rw [h]
         · exact Or.inr rfl
         · exact Or.inl h2
       | pred n ih =>
         rw [sub_eq_neg_add,zpow_add,zpow_neg_one,Perm.mul_apply]
         rcases ih with h | h <;> rw [h]
         · exact Or.inr hpi
         · exact Or.inl (_U p u)
     exact haux k
   · rintro (hv | hv)
     · rw [hv]
     · rw [hv];exact ⟨1,by simp⟩
 simp only [oL,horb,Finset.card_pair hne.symm]

private def _G (d f : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=f::ₘMultiset.replicate (d - f) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _z {d d' f f' : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (hd:d=d') (hf:f=f') (hr:_G d f b c w v):_G d' f' b c w v:=by
 subst hd;subst hf;exact hr

private lemma _Y {d f : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (hr:_G d f b c w v):_G d f c b v w:=by
 rcases hr with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl | rfl
     · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 exact ⟨x⁻¹,z⁻¹,y⁻¹,u,hxyz',htr',by rw [_F,hfx],
   by rw [_F,hfz],by rw [_F,hfy],
   by rw [_bK,hzu],by rw [_bK,hyu]⟩

private lemma _aR {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_I d b c w v):_G d (b.card+c.card - 1) b c w v:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩;exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩

private lemma _bi {d f v : ℕ} {cr:Multiset ℕ}
   (hr:_aF d f {d} (v::ₘcr)):_G d f {d} (v::ₘcr) d v:=by
 rcases hr with ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩;rcases _a (hfz ▸ mem_cons_self v cr) with ⟨u,hu⟩;exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,_v hfy u,hu⟩

private lemma _P {d f : ℕ} {x y z:Perm (Fin d)} {g:Fin d}
   (hxyz:x * y * z=1) (htr:Transitive x y z) (hf1:1≤ f)
   (hfx:fullCycleType x=f::ₘMultiset.replicate (d - f) 1)
   (hg:oL x g=f) (u:Fin d) :
   ∃ e:Fin d,y.SameCycle u e∧x.SameCycle g (y e):=by
 by_cases hy2:2≤ (fullCycleType y).card
 · have hf2:2≤ f:=by
     by_contra hlt
     have hf_eq1:f=1:=by omega
     have hx1:x=1:=Equiv.ext fun v => by
       have hv_mem:=_a6 x v;rw [hfx,hf_eq1] at hv_mem
       have hv1:oL x v=1:=by
         rcases mem_cons.mp hv_mem with h | h
         · exact h
         · exact (mem_replicate.mp h).2
       exact (_u x v).mp hv1
     have hzy:z=y⁻¹ := by
       rw [hx1,one_mul] at hxyz;exact eq_inv_of_mul_eq_one_right hxyz
     have htr_y : ∀ a b:Fin d,y.SameCycle a b:=by
       intro a b;rcases (_x hxyz).mp htr a b with ⟨p,hp,rfl⟩
       induction hp using closure_induction generalizing a with
       | mem s hs =>
         simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl
         · exact ⟨1,by simp⟩
         · rw [hzy];exact ⟨-1,by simp⟩
       | one => exact SameCycle.refl _ _
       | mul f1 f2 _ _ ih1 ih2 => exact (ih2 a).trans (ih1 (f2 a))
       | inv f _ ih =>
         have h:=(ih (f⁻¹ a)).symm;rw [_w] at h;exact h
     have hoLd:oL y u=d:=by
       have hu:_C y u=Finset.univ:=Finset.eq_univ_iff_forall.mpr (fun v => _k.mpr (htr_y u v));simp [oL,hu]
     have hd_mem:d ∈ fullCycleType y:=by
       have h:=_a6 y u;rw [hoLd] at h;exact h
     obtain ⟨rest,hrest⟩:=exists_cons_of_mem hd_mem;have hsum:(d::ₘrest).sum=d:=hrest ▸ _b0 y;rw [sum_cons] at hsum
     have hrest0:rest=0:=by
       by_contra hne
       rcases exists_mem_of_ne_zero hne with ⟨m,hm⟩;have hm_pos:=_bh y m (hrest ▸ mem_cons_of_mem hm);have hm_le:=le_sum_of_mem hm;omega
     have hcard1:(fullCycleType y).card=1:=by rw [hrest,hrest0];simp
     omega
   exact _cf hxyz htr hf2 hfx hg hy2 u
 · have hy_pos:1≤ (fullCycleType y).card :=
     card_pos.mpr (_S (_a6 y u))
   have hy1:(fullCycleType y).card=1:=by omega
   rcases card_eq_one.mp hy1 with ⟨m,hm⟩
   have hsum:m=d:=by
     have:=_b0 y;rw [hm,Multiset.sum_singleton] at this;exact this
   have hoLd:oL y u=d:=by
     rw [hsum] at hm;exact _v hm u
   have horb_univ:_C y u=Finset.univ :=
     Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];exact hoLd)
   refine ⟨y⁻¹ g,_k.mp (horb_univ ▸ mem_univ _),?_⟩;rw [_w]

private lemma _ab {d f : ℕ} {x y z:Perm (Fin d)} {g:Fin d}
   (hxyz:x * y * z=1) (htr:Transitive x y z) (hf1:1≤ f)
   (hfx:fullCycleType x=f::ₘMultiset.replicate (d - f) 1)
   (hg:oL x g=f) (u:Fin d) :
   ∃ e:Fin d,z.SameCycle u e∧x.SameCycle g (y e):=by
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl | rfl
     · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 have hfx':fullCycleType x⁻¹ = f::ₘMultiset.replicate (d - f) 1:=by
   rw [_F];exact hfx
 rcases _P hxyz' htr' hf1 hfx' (by rw [_bK];exact hg) u with ⟨e,hez,hex⟩
 have hzi:z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hex':x.SameCycle g (y e):=by
   rw [_aa,hzi,Perm.mul_apply] at hex
   exact hex.trans ⟨-1,by simp⟩
 exact ⟨e,(_aa z u e).mp hez,hex'⟩

private lemma _bv {d : ℕ} {x y z:Perm (Fin d)}
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   {a b:Fin d} (hab:a≠ b) (hza:z a=b) (hzb:z b=a) :
   let p0:Fin (d+2):=0;let p1:Fin (d+2):=(0:Fin (d+1)).succ;let a':Fin (d+2):=a.succ.succ;let b':Fin (d+2):=b.succ.succ;let x0:=_i (_i x);let y0:=_i (_i y);let z0:=_i (_i z);let x':=swap b' p0 * swap a' p1 * x0;let y':=y0 * swap p0 p1;let z':=(swap b' p0 * z0 * swap b' p0) * swap b' p1
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType y'=2::ₘfullCycleType y ∧
   fullCycleType z'=2::ₘfullCycleType z ∧
   oL y' p0=2∧oL z' p0=2 ∧
   (∀ u:Fin d,oL y' u.succ.succ=oL y u) ∧
   (∀ u:Fin d,u≠ a→ u≠ b→ oL z' u.succ.succ=oL z u) ∧
   (x.SameCycle a b→ fullCycleType x'+{oL x a}=fullCycleType x+{oL x a+2}) ∧
   (¬ x.SameCycle a b →
     fullCycleType x'+{oL x a,oL x b}=fullCycleType x+{oL x a+1,oL x b+1}):=by
 intro p0 p1 a' b' x0 y0 z0 x' y' z';have hp01:p0≠ p1:=(Fin.succ_ne_zero _).symm;have ha'0:a'≠ p0:=Fin.succ_ne_zero _;have hb'0:b'≠ p0:=Fin.succ_ne_zero _;have ha'1:a'≠ p1:=fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h);have hb'1:b'≠ p1:=fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h);have ha'b':a'≠ b':=fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
 have hxinv:x⁻¹ = y * z:=by
   calc x⁻¹ = x⁻¹ * (x * y * z):=by rw [hxyz,mul_one]
     _=y * z:=by group
 have hyz_eq:y' * z'=x0⁻¹ * swap a' p1 * swap b' p0:=by
   apply Equiv.ext;intro v
   have h0:x0⁻¹ = y0 * z0:=by
     simp only [x0,y0,z0,_cH,← _bx,hxinv]
   refine Fin.cases ?_ (fun v1 => Fin.cases ?_ (fun u => ?_) v1) v
   · show (y' * z') p0=(x0⁻¹ * swap a' p1 * swap b' p0) p0
     simp only [Perm.mul_apply,y',z',h0,
       swap_apply_of_ne_of_ne hb'0.symm hp01,swap_apply_right,
       swap_apply_of_ne_of_ne ha'b'.symm hb'1]
     have hz0b:z0 b'=a':=by simp only [z0,b',a',_A,hzb]
     rw [hz0b,swap_apply_of_ne_of_ne ha'b' ha'0,swap_apply_of_ne_of_ne ha'0 ha'1]
   · show (y' * z') p1=(x0⁻¹ * swap a' p1 * swap b' p0) p1
     simp only [Perm.mul_apply,y',z',h0,
       swap_apply_right,swap_apply_left,swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
     have hz0p0:z0 p0=p0:=_H _
     have hz0a:z0 a'=b':=by simp only [z0,a',b',_A,hza]
     rw [hz0p0,swap_apply_right,swap_apply_of_ne_of_ne hb'0 hb'1,hz0a]
   · by_cases hua:u=a
     · subst hua
       show (y' * z') a'=(x0⁻¹ * swap a' p1 * swap b' p0) a'
       simp only [Perm.mul_apply,y',z',h0,
         swap_apply_of_ne_of_ne ha'b' ha'1,swap_apply_of_ne_of_ne ha'b' ha'0,swap_apply_left]
       have hz0a:z0 a'=b':=by simp only [z0,a',b',_A,hza]
       have hz0p1:z0 p1=p1:=by simp only [z0,p1,_A,_H]
       rw [hz0a,swap_apply_left,swap_apply_left,hz0p1]
     · by_cases hub:u=b
       · subst hub
         show (y' * z') b'=(x0⁻¹ * swap a' p1 * swap b' p0) b'
         simp only [Perm.mul_apply,y',z',h0,
           swap_apply_left,swap_apply_of_ne_of_ne hb'1.symm hp01.symm,
           swap_apply_of_ne_of_ne ha'0.symm hp01]
         have hz0p1:z0 p1=p1:=by simp only [z0,p1,_A,_H]
         have hz0p0:z0 p0=p0:=_H _;rw [hz0p1,swap_apply_of_ne_of_ne hb'1.symm hp01.symm,swap_apply_right,hz0p0]
       · have hu'a:u.succ.succ≠ a':=fun h => hua (Fin.succ_injective _ (Fin.succ_injective _ h));have hu'b:u.succ.succ≠ b':=fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h));have hu'0:u.succ.succ≠ p0:=Fin.succ_ne_zero _;have hu'1:u.succ.succ≠ p1:=fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
         have hzub:(z u).succ.succ≠ b':=fun h => by
           have:=Fin.succ_injective _ (Fin.succ_injective _ h);exact hua (z.injective (this.trans hza.symm))
         have hzu0:(z u).succ.succ≠ p0:=Fin.succ_ne_zero _;have hzu1:(z u).succ.succ≠ p1:=fun h => Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
         simp only [Perm.mul_apply,z0,y',z',h0,
           swap_apply_of_ne_of_ne hu'b hu'1,swap_apply_of_ne_of_ne hu'b hu'0,
           swap_apply_of_ne_of_ne hu'a hu'1,swap_apply_of_ne_of_ne hzub hzu0,
           swap_apply_of_ne_of_ne hzu0 hzu1,_A]
 have hxyz':x' * y' * z'=1:=by
   rw [mul_assoc,hyz_eq]
   calc (swap b' p0 * swap a' p1 * x0) * (x0⁻¹ * swap a' p1 * swap b' p0)
       = swap b' p0 * swap a' p1 * (x0 * x0⁻¹) * swap a' p1 * swap b' p0:=by group
     _=swap b' p0 * (swap a' p1 * swap a' p1) * swap b' p0:=by simp [mul_assoc]
     _=1:=by simp
 have htr':Transitive x' y' z':=by
   rw [_x hxyz'];have htr_yz:=(_x hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d+2))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have hz'p0:z' p0=a':=by
     simp only [z',z0,p0,p1,a',b',Perm.mul_apply,
       swap_apply_of_ne_of_ne hb'0.symm hp01,swap_apply_right,_A,hzb,swap_apply_of_ne_of_ne ha'b' ha'0]
   have hy'p0:y' p0=p1:=by
     simp only [y',y0,Perm.mul_apply,swap_apply_left,p1,_A,_H]
   have hz'p1:z' p1=b':=by
     simp only [z',z0,p0,p1,b',Perm.mul_apply,swap_apply_right,swap_apply_left,_H]
   have hz'a':z' a'=p0:=by
     simp only [z',z0,p0,p1,a',b',Perm.mul_apply,
       swap_apply_of_ne_of_ne ha'b' ha'1,swap_apply_of_ne_of_ne ha'b' ha'0,
       _A,hza,swap_apply_left]
   have hz'b':z' b'=p1:=by
     simp only [z',z0,p0,p1,b',Perm.mul_apply,swap_apply_left,
       swap_apply_of_ne_of_ne hb'1.symm hp01.symm,_H,_A]
   have hstep : ∀ u:Fin d,
       (∃ g ∈ G,g u.succ.succ=(y u).succ.succ) ∧
       (∃ g ∈ G,g u.succ.succ=(z u).succ.succ):=by
     intro u;have hu0:u.succ.succ≠ p0:=Fin.succ_ne_zero _;have hu1:u.succ.succ≠ p1:=fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
     refine ⟨⟨y',hy',by simp only [y',y0,Perm.mul_apply,swap_apply_of_ne_of_ne hu0 hu1,_A]⟩,?_⟩
     by_cases hua:u=a
     · subst hua;refine ⟨z' * y' * z',G.mul_mem (G.mul_mem hz' hy') hz',?_⟩;simp only [Perm.mul_apply,hza];change z' (y' (z' a'))=b';rw [hz'a',hy'p0,hz'p1]
     · by_cases hub:u=b
       · subst hub
         have hy'p1:y' p1=p0:=by
           simp only [y',y0,Perm.mul_apply,swap_apply_right,p0,_H]
         refine ⟨z' * y' * z',G.mul_mem (G.mul_mem hz' hy') hz',?_⟩;simp only [Perm.mul_apply,hzb];change z' (y' (z' b'))=a';rw [hz'b',hy'p1,hz'p0]
       · have hu'b:u.succ.succ≠ b':=fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
         have hzub:(z u).succ.succ≠ b':=fun h =>
           hua (z.injective ((Fin.succ_injective _ (Fin.succ_injective _ h)).trans hza.symm))
         have hzu0:(z u).succ.succ≠ p0:=Fin.succ_ne_zero _;refine ⟨z',hz',?_⟩
         simp only [z',z0,p0,p1,b',Perm.mul_apply,swap_apply_of_ne_of_ne hu'b hu1,
           swap_apply_of_ne_of_ne hu'b hu0,_A,swap_apply_of_ne_of_ne hzub hzu0]
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ u:Fin d,∃ g ∈ G,g u.succ.succ=(g0 u).succ.succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro u;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl
       · exact (hstep u).1
       · exact (hstep u).2
     | one => intro u;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro u;rcases ih2 u with ⟨g2,hg2,h2⟩;rcases ih1 (f2 u) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by rw [Perm.mul_apply,h2,h1,Perm.mul_apply]⟩
     | inv f _ ih =>
       intro u;rcases ih (f⁻¹ u) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩;rw [_w] at h;exact (Perm.inv_eq_iff_eq).mpr h.symm
   have hreach0 : ∀ v:Fin (d+2),∃ g ∈ G,g p0=v:=by
     intro v
     refine Fin.cases ⟨1,G.one_mem,rfl⟩ (fun v1 => Fin.cases ⟨y',hy',hy'p0⟩ (fun u => ?_) v1) v
     rcases htr_yz a u with ⟨g0,hg0,hga⟩;rcases hlift g0 hg0 a with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by rw [Perm.mul_apply,hz'p0,hgg,hga]⟩
   intro i j;rcases hreach0 i with ⟨gi,hgi,hi⟩;rcases hreach0 j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by rw [Perm.mul_apply,← hi,_U,hj]⟩

 have hny0 : ¬ y0.SameCycle p0 p1:=fun h => _e (_i y) 0 h.symm;have hoy0:oL y0 p0=1:=_T (_i y)
 have hoy1:oL y0 p1=1:=by rw [show oL y0 p1=oL (_i y) 0 from _y (_i y) 0,_T]
 have hfy':fullCycleType y'=2::ₘfullCycleType y:=by
   have h:=_m y0 hny0;rw [hoy0,hoy1,_J,_J] at h;have hpair:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [hpair] at h
   have h1:fullCycleType y'+({1}+{1})=(2::ₘfullCycleType y)+({1}+{1}):=by
     rw [h];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hoLy'0:oL y' p0=2:=by rw [_M y0 hny0,hoy0,hoy1]
 have hoLy'_succ : ∀ u:Fin d,oL y' u.succ.succ=oL y u:=by
   intro u;have h1 : ¬ y0.SameCycle p0 u.succ.succ:=fun h => _e (_i y) u.succ h.symm
   have h2 : ¬ y0.SameCycle p1 u.succ.succ:=fun h =>
     _e y u ((_q (_i y) 0 u.succ).mp h).symm
   rw [_K y0 h1 h2,_y,_y]

 set z1:=swap b' p0 * z0 * swap b' p0
 have hz1_b':z1 b'=b':=by simp [z1,z0,p0,b',_H]
 have hz1_p1:z1 p1=p1:=by
   simp only [z1,z0,Perm.mul_apply,swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
   have hz0p1:_i (_i z) p1=p1:=by simp only [p1,_A,_H]
   rw [hz0p1,swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
 have hnz1 : ¬ z1.SameCycle b' p1:=by
   intro hsc;have:=_au hz1_b';have hmem:p1 ∈ _C z1 b':=_k.mpr hsc;rw [this,mem_singleton] at hmem;exact hb'1 hmem.symm
 have hoz1_b':oL z1 b'=1:=(_u z1 b').mpr hz1_b';have hoz1_p1:oL z1 p1=1:=(_u z1 p1).mpr hz1_p1
 have hfz1:fullCycleType z1=fullCycleType z+{1}+{1}:=by
   have hinv:swap b' p0=(swap b' p0)⁻¹ := by simp
   rw [show z1=swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv],_bb,
     _J,_J]
 have hfz':fullCycleType z'=2::ₘfullCycleType z:=by
   have h:=_m z1 hnz1;rw [hoz1_b',hoz1_p1,hfz1] at h;have hpair:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [hpair] at h
   have h1:fullCycleType z'+({1}+{1})=(2::ₘfullCycleType z)+({1}+{1}):=by
     rw [h];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hz'p0:z' p0=a':=by
   simp only [z',z0,p0,p1,a',b',Perm.mul_apply,
     swap_apply_of_ne_of_ne hb'0.symm hp01,swap_apply_right,_A,hzb,swap_apply_of_ne_of_ne ha'b' ha'0]
 have hz'a':z' a'=p0:=by
   simp only [z',z0,p0,p1,a',b',Perm.mul_apply,
     swap_apply_of_ne_of_ne ha'b' ha'1,swap_apply_of_ne_of_ne ha'b' ha'0,
     _A,hza,swap_apply_left]
 have hoLz'0:oL z' p0=2:=_a4 (by rw [hz'p0];exact ha'0) (by rw [hz'p0,hz'a'])
 have hoLz'_succ : ∀ u:Fin d,u≠ a→ u≠ b→ oL z' u.succ.succ=oL z u:=by
   intro u hua hub;have hu'b:u.succ.succ≠ b':=fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h));have hu'1:u.succ.succ≠ p1:=fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
   have h1 : ¬ z1.SameCycle b' u.succ.succ:=by
     intro hsc;have hmem:u.succ.succ ∈ _C z1 b':=_k.mpr hsc;rw [_au hz1_b',mem_singleton] at hmem;exact hu'b hmem
   have h2 : ¬ z1.SameCycle p1 u.succ.succ:=by
     intro hsc;have hmem:u.succ.succ ∈ _C z1 p1:=_k.mpr hsc;rw [_au hz1_p1,mem_singleton] at hmem;exact hu'1 hmem
   rw [_K z1 h1 h2];have hu'0:u.succ.succ≠ p0:=Fin.succ_ne_zero _;have hfix:swap b' p0 u.succ.succ=u.succ.succ:=swap_apply_of_ne_of_ne hu'b hu'0
   have hinv:swap b' p0=(swap b' p0)⁻¹ := by simp
   have hcard:(_C z1 u.succ.succ).card=(_C z0 u.succ.succ).card:=by
     refine card_bij (fun w _ => swap b' p0 w) ?_ (fun _ _ _ _ h => (swap b' p0).injective h) ?_
     · intro w hw;rcases _k.mp hw with ⟨k,hk⟩;rw [_k];refine ⟨k,?_⟩
       rw [show z1=swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv],conj_zpow,
         Perm.mul_apply,Perm.mul_apply,← hinv,hfix] at hk
       have:=congrArg (swap b' p0) hk;simpa using this
     · intro w hw;rcases _k.mp hw with ⟨k,hk⟩
       refine ⟨swap b' p0 w,_k.mpr ⟨k,?_⟩,by simp⟩
       rw [show z1=swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv],conj_zpow,
         Perm.mul_apply,Perm.mul_apply,← hinv,hfix,hk]
   change (_C z1 u.succ.succ).card=oL z u
   rw [hcard,show (_C z0 u.succ.succ).card=oL z0 u.succ.succ from rfl,
     _y,_y]

 set x1:=swap a' p1 * x0
 have hnx0 : ¬ x0.SameCycle a' p1:=fun h =>
   _e x a ((_q (_i x) a.succ 0).mp h)
 have hox0_a:oL x0 a'=oL x a:=by rw [_y,_y]
 have hox0_b:oL x0 b'=oL x b:=by rw [_y,_y]
 have hox0_p1:oL x0 p1=1:=by rw [_y,_T]
 have hfx1:fullCycleType x1+{oL x a}=fullCycleType x+{oL x a+1}+{1}:=by
   have h:=_a1 x0 hnx0;rw [hox0_a,hox0_p1,_J,_J] at h;have hpair:({oL x a,1}:Multiset ℕ)={oL x a}+{1}:=rfl;rw [hpair] at h
   have h1:(fullCycleType x1+{oL x a})+{1}=(fullCycleType x+{oL x a+1}+{1})+{1}:=by
     rw [add_assoc,h];abel
   exact add_right_cancel h1
 have hx1_p0:x1 p0=p0:=by
   simp only [x1,x0,Perm.mul_apply];have hx0p0:_i (_i x) p0=p0:=_H _;rw [hx0p0,swap_apply_of_ne_of_ne ha'0.symm hp01]
 have hnx1 : ¬ x1.SameCycle b' p0:=by
   intro hsc;have hmem:b' ∈ _C x1 p0:=_k.mpr hsc.symm;rw [_au hx1_p0,mem_singleton] at hmem;exact hb'0 hmem
 have hox1_p0:oL x1 p0=1:=(_u x1 p0).mpr hx1_p0;have hx'_eq:x'=swap b' p0 * x1:=mul_assoc _ _ _;have hfx'_step:=_a1 x1 hnx1;rw [← hx'_eq,hox1_p0] at hfx'_step;refine ⟨hxyz',htr',hfy',hfz',hoLy'0,hoLz'0,hoLy'_succ,hoLz'_succ,?_,?_⟩
 · intro hsc
   have hsc0:x0.SameCycle a' b' :=
     (_q (_i x) a.succ b.succ).mpr ((_q x a b).mpr hsc)
   have hsc1:x1.SameCycle a' b':=(_p x0 hnx0 b').mpr (Or.inl hsc0)
   have hox1_b:oL x1 b'=oL x a+1:=by
     rw [← _b hsc1,_aq x0 hnx0,hox0_a,hox0_p1]
   rw [hox1_b] at hfx'_step;have hpair:({oL x a+1,1}:Multiset ℕ)={oL x a+1}+{1}:=rfl;rw [hpair] at hfx'_step
   have h1:(fullCycleType x'+{oL x a})+({oL x a+1}+{1}) =
       (fullCycleType x+{oL x a+2})+({oL x a+1}+{1}):=by
     calc (fullCycleType x'+{oL x a})+({oL x a+1}+{1})
         = (fullCycleType x'+({oL x a+1}+{1}))+{oL x a}:=by abel
       _=(fullCycleType x1+{oL x a})+{oL x a+1+1}:=by rw [hfx'_step];abel
       _=(fullCycleType x+{oL x a+2})+({oL x a+1}+{1}):=by
           rw [hfx1,show oL x a+1+1=oL x a+2 by omega];abel
   exact add_right_cancel h1
 · intro hnsc
   have hna : ¬ x0.SameCycle a' b':=fun h =>
     hnsc ((_q x a b).mp ((_q (_i x) a.succ b.succ).mp h))
   have hnp1 : ¬ x0.SameCycle p1 b':=fun h =>
     _e x b ((_q (_i x) 0 b.succ).mp h).symm
   have hox1_b:oL x1 b'=oL x b:=by rw [_at x0 hna hnp1,hox0_b]
   rw [hox1_b] at hfx'_step;have hpair1:({oL x b,1}:Multiset ℕ)={oL x b}+{1}:=rfl;have hpair2:({oL x a,oL x b}:Multiset ℕ)={oL x a}+{oL x b}:=rfl;have hpair3:({oL x a+1,oL x b+1}:Multiset ℕ)={oL x a+1}+{oL x b+1}:=rfl;rw [hpair1] at hfx'_step;rw [hpair2,hpair3]
   have h1:(fullCycleType x'+({oL x a}+{oL x b}))+{1} =
       (fullCycleType x+({oL x a+1}+{oL x b+1}))+{1}:=by
     calc (fullCycleType x'+({oL x a}+{oL x b}))+{1}
         = (fullCycleType x'+({oL x b}+{1}))+{oL x a}:=by abel
       _=(fullCycleType x1+{oL x a})+{oL x b+1}:=by rw [hfx'_step];abel
       _=(fullCycleType x+({oL x a+1}+{oL x b+1}))+{1}:=by rw [hfx1];abel
   exact add_right_cancel h1

private lemma _an {d : ℕ} {b cr:Multiset ℕ}
   (hr:_aF d d b (2::ₘcr)) :
   _G (d+2) (d+2) (2::ₘb) (2::ₘ2::ₘcr) 2 2:=by
 rcases hr with ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩
 have hfx_sing:fullCycleType x={d}:=by simpa using hfx
 rcases _a (hfz ▸ mem_cons_self 2 cr) with ⟨a,ha⟩;set b0:=z a
 have hab:a≠ b0:=by
   intro heq;have:=(_u z a).mpr heq.symm;omega
 have hzb:z b0=a:=by
   have hsub:({a,b0}:Finset (Fin d)) ⊆ _C z a:=by
     intro v hv;simp only [mem_insert,mem_singleton] at hv;rcases hv with hv | hv
     · rw [hv];exact _aV z a
     · rw [hv];exact _k.mpr ⟨1,by simp [b0]⟩
   have heq:({a,b0}:Finset (Fin d))=_C z a :=
     eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab];exact le_of_eq ha)
   have hzb_mem:z b0 ∈ ({a,b0}:Finset (Fin d)):=by
     rw [heq];exact _k.mpr ⟨2,by simp [b0,pow_two]⟩
   simp only [mem_insert,mem_singleton] at hzb_mem;rcases hzb_mem with h | h
   · exact h
   · exact absurd (z.injective h) hab.symm
 rcases _bv hxyz htr hab rfl hzb with
   ⟨hxyz',htr',hfy',hfz',hoLy0,hoLz0,_,_,hfx_same,_⟩
 have hsc_x:x.SameCycle a b0:=by
   have hoLa:oL x a=d:=_v hfx_sing a
   have huniv:_C x a=Finset.univ:=Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];exact hoLa)
   exact _k.mp (huniv ▸ mem_univ b0)
 have hfx_s:=hfx_same hsc_x;rw [_v hfx_sing a,hfx_sing] at hfx_s
 have hfx':fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0:Fin (d+1)).succ * _i (_i x)) =
     (d+2)::ₘMultiset.replicate (d+2 - (d+2)) 1:=by
   have h1:fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0:Fin (d+1)).succ * _i (_i x))+{d} =
       ({d+2}:Multiset ℕ)+{d}:=by rw [hfx_s,add_comm]
   have h2:=add_right_cancel h1;simpa using h2
 exact ⟨_,_,_,0,hxyz',htr',hfx',by rw [hfy',hfy],by rw [hfz',hfz],hoLy0,hoLz0⟩

private lemma _aS {d w v : ℕ} {br cr:Multiset ℕ}
   (hr:_G d d (w::ₘbr) (v::ₘ2::ₘcr) w v) :
   _G (d+2) (d+2) (w::ₘ2::ₘbr) (v::ₘ2::ₘ2::ₘcr) w v:=by
 rcases hr with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hfx_sing:fullCycleType x={d}:=by simpa using hfx
 rcases _E z u (by rw [hzu,hfz]) with ⟨a,hnz_u,ha⟩
 set b0:=z a
 have hab:a≠ b0:=fun heq => by have:=(_u z a).mpr heq.symm;omega
 have hzb:z b0=a:=by
   have hsub:({a,b0}:Finset (Fin d)) ⊆ _C z a:=by
     intro q hq;simp only [mem_insert,mem_singleton] at hq;rcases hq with hq | hq
     · rw [hq];exact _aV z a
     · rw [hq];exact _k.mpr ⟨1,by simp [b0]⟩
   have heq:({a,b0}:Finset (Fin d))=_C z a :=
     eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab];exact le_of_eq ha)
   have hzb_mem:z b0 ∈ ({a,b0}:Finset (Fin d)):=by
     rw [heq];exact _k.mpr ⟨2,by simp [b0,pow_two]⟩
   simp only [mem_insert,mem_singleton] at hzb_mem;rcases hzb_mem with h | h
   · exact h
   · exact absurd (z.injective h) hab.symm
 have hua:u≠ a:=fun h => hnz_u (h ▸ SameCycle.refl z u)
 have hub:u≠ b0:=fun h => hnz_u (h ▸ ⟨1,by simpa using hzb⟩)
 rcases _bv hxyz htr hab rfl hzb with
   ⟨hxyz',htr',hfy',hfz',_,_,hoLy_s,hoLz_s,hfx_same,_⟩
 have hsc_x:x.SameCycle a b0:=by
   have hoLa:oL x a=d:=_v hfx_sing a
   have huniv:_C x a=Finset.univ:=Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];exact hoLa)
   exact _k.mp (huniv ▸ mem_univ b0)
 have hfx_s:=hfx_same hsc_x;rw [_v hfx_sing a,hfx_sing] at hfx_s
 have hfx':fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0:Fin (d+1)).succ * _i (_i x)) =
     (d+2)::ₘMultiset.replicate (d+2 - (d+2)) 1:=by
   have h1:fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0:Fin (d+1)).succ * _i (_i x))+{d} =
       ({d+2}:Multiset ℕ)+{d}:=by rw [hfx_s,add_comm]
   simpa using add_right_cancel h1
 refine ⟨_,_,_,u.succ.succ,hxyz',htr',hfx',?_,?_,(hoLy_s u).trans hyu,(hoLz_s u hua hub).trans hzu⟩
 · rw [hfy',hfy,cons_swap]
 · rw [hfz',hfz,cons_swap]

private lemma _a8 {d f w v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hf1:1≤ f) (hfd:f≤ d)
   (hr:_aF d f (w::ₘb_rem) (v::ₘc_rem)) :
   _G (d+2) (f+2) ((w+2)::ₘb_rem) ((v+2)::ₘc_rem) (w+2) (v+2):=by
 rcases hr with ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩;rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _a (hfy ▸ mem_cons_self w b_rem) with ⟨u₁,hu₁⟩;rcases _a (hfz ▸ mem_cons_self v c_rem) with ⟨u₂,hu₂⟩;rcases _P hxyz htr hf1 hfx hg u₁ with ⟨e₁,he₁_y,he₁_x⟩;rcases _ab hxyz htr hf1 hfx hg u₂ with ⟨e₂,he₂_z,he₂_x⟩;have hoe₁_y:oL y e₁ = w:=(_b he₁_y).symm.trans hu₁;have hoe₂_z:oL z e₂ = v:=(_b he₂_z).symm.trans hu₂;have hoe₁_x:oL x (y e₁)=f:=(_b he₁_x).symm.trans hg
 rcases _by hxyz htr e₁ with
   ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hoLy₁_0,hoLz₁_0,_,_,_,hoLz₁_succ⟩
 set t₁ := swap e₁.succ (0:Fin (d+1));set ty₁ := swap (y e₁).succ (0:Fin (d+1));set x₁ := _i x * ty₁;set y₁ := _i y * t₁;set z₁ := _i z
 have hfx₁_eq:fullCycleType x₁ = (f+1)::ₘMultiset.replicate (d - f) 1:=by
   rw [hoe₁_x,hfx] at hfx₁
   exact add_right_cancel (by rw [hfx₁];simp only [← singleton_add];abel)
 have hfy₁_eq:fullCycleType y₁ = (w+1)::ₘb_rem:=by
   rw [hoe₁_y,hfy] at hfy₁
   exact add_right_cancel (by rw [hfy₁];simp only [← singleton_add];abel)
 have hfz₁_eq:fullCycleType z₁ = 1::ₘv::ₘc_rem:=by rw [hfz₁,hfz,_r]
 have hnx₁ : ¬ (_i x).SameCycle (y e₁).succ 0:=_e x (y e₁)
 have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ)=f+1:=by
   have hleft:oL x₁ (y e₁).succ=f+1:=by
     rw [_M (_i x) hnx₁,_y,_T,hoe₁_x]
   by_cases heq:e₂ = e₁
   · subst heq
     have hy1_val:y₁ e₂.succ=0:=by
       show _i y (swap e₂.succ 0 e₂.succ)=0;rw [swap_apply_left,_H]
     rw [hy1_val]
     have hsc0:x₁.SameCycle (y e₂).succ 0 :=
       (_f (_i x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
     rw [← _b hsc0,hleft]
   · have hne:e₂.succ≠ e₁.succ:=fun h => heq (Fin.succ_injective _ h)
     have hy1_val:y₁ e₂.succ=(y e₂).succ:=by
       show _i y (swap e₁.succ 0 e₂.succ)=(y e₂).succ
       rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂),_A]
     rw [hy1_val]
     have hsc_e:(_i x).SameCycle (y e₁).succ (y e₂).succ :=
       (_q x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
     have hsc1:x₁.SameCycle (y e₁).succ (y e₂).succ :=
       (_f (_i x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
     rw [← _b hsc1,hleft]
 have hoLz₁_e₂ : oL z₁ e₂.succ=v:=(hoLz₁_succ e₂).1.trans hoe₂_z
 rcases _aT hxyz₁ htr₁ e₂.succ with
   ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hoLy₂_0,hoLz₂_0,hz₂_sc0,hz₂_other,_,hy₂_succ⟩
 set t₂ := swap e₂.succ.succ (0:Fin (d+2));set ty₂ := swap (y₁ e₂.succ).succ (0:Fin (d+2));set x₂ := _i x₁ * ty₂;set y₂ := _i y₁;set z₂ := t₂ * _i z₁
 have hfx₂_eq:fullCycleType x₂ = (f+2)::ₘMultiset.replicate (d+2 - (f+2)) 1:=by
   rw [hoLx₁_ye₂,hfx₁_eq] at hfx₂
   have hsub:d+2 - (f+2)=d - f:=by omega
   rw [hsub]
   exact add_right_cancel (by rw [hfx₂];simp only [← singleton_add];abel)
 have hfy₂_eq:fullCycleType y₂ = 1::ₘ(w+1)::ₘb_rem:=by rw [hfy₂,hfy₁_eq,_r]
 have hfz₂_eq:fullCycleType z₂ = 1::ₘ(v+1)::ₘc_rem:=by
   rw [hoLz₁_e₂,hfz₁_eq] at hfz₂
   exact add_right_cancel (by rw [hfz₂];simp only [← singleton_add];abel)
 set p₁ : Fin (d+2):=(0:Fin (d+1)).succ;set p₂ : Fin (d+2):=0;have hny₂ : ¬ y₂.SameCycle p₁ p₂ := _e y₁ 0;have hnz₁ : ¬ z₁.SameCycle e₂.succ 0:=_e z e₂;have hz₂_p₁ := hz₂_other (0:Fin (d+1)) hnz₁;have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
 have hoLy₂_p₁ : oL y₂ p₁ = w+1:=by rw [(hy₂_succ 0).1,hoLy₁_0,hoe₁_y]
 have hoLz₂_p₁ : oL z₂ p₁ = 1:=by rw [hz₂_p₁.1,hoLz₁_0]
 have hoLz₂_p₂ : oL z₂ p₂ = v+1:=by rw [hoLz₂_0,hoLz₁_e₂]
 rcases _aL hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃,htr₃,hfy₃,hfz₃⟩
 have hfy₃_eq:fullCycleType (y₂ * swap p₁ p₂)=(w+2)::ₘb_rem:=by
   rw [hoLy₂_p₁,hoLy₂_0,hfy₂_eq] at hfy₃;have hpair:({w+1,1}:Multiset ℕ)={w+1}+{1}:=rfl;rw [hpair] at hfy₃
   exact add_right_cancel (by rw [hfy₃];simp only [← singleton_add];abel)
 have hfz₃_eq:fullCycleType (swap p₁ p₂ * z₂)=(v+2)::ₘc_rem:=by
   rw [hoLz₂_p₁,hoLz₂_p₂,hfz₂_eq] at hfz₃;have hpair:({1,v+1}:Multiset ℕ)={1}+{v+1}:=rfl;rw [hpair] at hfz₃
   exact add_right_cancel (by rw [hfz₃,show 1+(v+1)=v+2 by omega];simp only [← singleton_add];abel)
 have hoLy₃_p₂ : oL (y₂ * swap p₁ p₂) p₂ = w+2:=by
   have hsc:=(_f y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂));rw [← _b hsc,_M y₂ hny₂,hoLy₂_p₁,hoLy₂_0]
 have hoLz₃_p₂ : oL (swap p₁ p₂ * z₂) p₂ = v+2:=by
   have hsc:=(_p z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂));rw [← _b hsc,_aq z₂ hnz₂,hoLz₂_p₁,hoLz₂_p₂];omega
 exact ⟨x₂,y₂ * swap p₁ p₂,swap p₁ p₂ * z₂,p₂,hxyz₃,htr₃,hfx₂_eq,hfy₃_eq,hfz₃_eq,
   hoLy₃_p₂,hoLz₃_p₂⟩

private lemma _aB (t : ℕ) :
   ∀ {d f w v : ℕ} {br cr:Multiset ℕ},f≤ d →
   _G d f (w::ₘbr) (v::ₘcr) w v →
   _G (d+t) f ((w+t)::ₘbr) ((v+t)::ₘcr) (w+t) (v+t):=by
 induction t with
 | zero => intro d f w v br cr _ hr;simpa using hr
 | succ t ih =>
   intro d f w v br cr hfd hr;rcases ih hfd hr with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩;rcases _bX hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_same,_,hz_same⟩
   have hfx_eq:fullCycleType (swap u.succ 0 * _i x * swap u.succ 0) =
       f::ₘMultiset.replicate (d+t+1 - f) 1:=by
     rw [hfx',hfx,cons_add]
     have hrep:Multiset.replicate (d+t - f) 1+{1}=Multiset.replicate (d+t+1 - f) 1:=by
       rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [hrep]
   have hfy_eq:fullCycleType (swap u.succ 0 * _i y)=(w+t+1)::ₘbr:=by
     rw [hyu,hfy] at hfy'
     exact add_right_cancel (by rw [hfy'];simp only [← singleton_add];abel)
   have hfz_eq:fullCycleType (_i z * swap u.succ 0)=(v+t+1)::ₘcr:=by
     rw [hzu,hfz] at hfz'
     exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
   exact _z (by omega) rfl ⟨_,_,_,u.succ,hxyz',htr',hfx_eq,hfy_eq,hfz_eq,
     by rw [(hy_same u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_same u (SameCycle.refl _ _)).1,hzu];omega⟩

private lemma _aj (t : ℕ) {d f w v w' v' : ℕ}
   {br cr:Multiset ℕ} (hf1:1≤ f) (hfd:f≤ d)
   (hr:_G d f (w::ₘw'::ₘbr) (v::ₘv'::ₘcr) w v) :
   _G (d+2+t) (f+2) (w::ₘ(w'+2+t)::ₘbr) (v::ₘ(v'+2+t)::ₘcr) w v:=by
 have hstep0 : ∃ (x y z:Perm (Fin (d+2))) (u e:Fin (d+2)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(f+2)::ₘMultiset.replicate (d+2 - (f+2)) 1 ∧
     fullCycleType y=w::ₘ(w'+2)::ₘbr ∧
     fullCycleType z=v::ₘ(v'+2)::ₘcr ∧
     oL y u=w∧oL z u=v∧oL y e=w'+2∧oL z e=v'+2 ∧
     ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u:=by
   rcases hr with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩;rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩
   rcases _E y u (by rw [hyu,hfy]) with ⟨u₁,hny_u,hu₁⟩
   rcases _E z u (by rw [hzu,hfz]) with ⟨u₂,hnz_u,hu₂⟩
   rcases _P hxyz htr hf1 hfx hg u₁ with ⟨e₁,he₁_y,he₁_x⟩;rcases _ab hxyz htr hf1 hfx hg u₂ with ⟨e₂,he₂_z,he₂_x⟩;have hoe₁_y:oL y e₁ = w':=(_b he₁_y).symm.trans hu₁;have hoe₂_z:oL z e₂ = v':=(_b he₂_z).symm.trans hu₂;have hoe₁_x:oL x (y e₁)=f:=(_b he₁_x).symm.trans hg;have hny_e1u : ¬ y.SameCycle e₁ u:=fun h => hny_u (he₁_y.trans h).symm;have hnz_e2u : ¬ z.SameCycle e₂ u:=fun h => hnz_u (he₂_z.trans h).symm
   rcases _by hxyz htr e₁ with
     ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hoLy₁_0,hoLz₁_0,hy1_sc0,hy1_other,_,hoLz₁_succ⟩
   set x₁ := _i x * swap (y e₁).succ (0:Fin (d+1));set y₁ := _i y * swap e₁.succ (0:Fin (d+1));set z₁ := _i z
   have hfx₁_eq:fullCycleType x₁ = (f+1)::ₘMultiset.replicate (d - f) 1:=by
     rw [hoe₁_x,hfx] at hfx₁
     exact add_right_cancel (by rw [hfx₁];simp only [← singleton_add];abel)
   have hfy₁_eq:fullCycleType y₁ = w::ₘ(w'+1)::ₘbr:=by
     rw [hoe₁_y,hfy] at hfy₁
     exact add_right_cancel (by rw [hfy₁];simp only [← singleton_add];abel)
   have hfz₁_eq:fullCycleType z₁ = 1::ₘv::ₘv'::ₘcr:=by rw [hfz₁,hfz,_r]
   have hnx₁ : ¬ (_i x).SameCycle (y e₁).succ 0:=_e x (y e₁)
   have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ)=f+1:=by
     have hleft:oL x₁ (y e₁).succ=f+1:=by
       rw [_M (_i x) hnx₁,_y,_T,hoe₁_x]
     by_cases heq:e₂ = e₁
     · subst heq
       have hy1_val:y₁ e₂.succ=0:=by
         show _i y (swap e₂.succ 0 e₂.succ)=0;rw [swap_apply_left,_H]
       rw [hy1_val]
       have hsc0:x₁.SameCycle (y e₂).succ 0 :=
         (_f (_i x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
       rw [← _b hsc0,hleft]
     · have hne:e₂.succ≠ e₁.succ:=fun h => heq (Fin.succ_injective _ h)
       have hy1_val:y₁ e₂.succ=(y e₂).succ:=by
         show _i y (swap e₁.succ 0 e₂.succ)=(y e₂).succ
         rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂),_A]
       rw [hy1_val]
       have hsc_e:(_i x).SameCycle (y e₁).succ (y e₂).succ :=
         (_q x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
       have hsc1:x₁.SameCycle (y e₁).succ (y e₂).succ :=
         (_f (_i x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
       rw [← _b hsc1,hleft]
   have hoLz₁_e₂ : oL z₁ e₂.succ=v':=(hoLz₁_succ e₂).1.trans hoe₂_z
   rcases _aT hxyz₁ htr₁ e₂.succ with
     ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hoLy₂_0,hoLz₂_0,hz₂_sc0,hz₂_other,_,hy₂_succ⟩
   set x₂ := _i x₁ * swap (y₁ e₂.succ).succ (0:Fin (d+2));set y₂ := _i y₁;set z₂ := swap e₂.succ.succ (0:Fin (d+2)) * _i z₁
   have hfx₂_eq:fullCycleType x₂ = (f+2)::ₘMultiset.replicate (d+2 - (f+2)) 1:=by
     rw [hoLx₁_ye₂,hfx₁_eq] at hfx₂
     rw [show d+2 - (f+2)=d - f by omega]
     exact add_right_cancel (by rw [hfx₂];simp only [← singleton_add];abel)
   have hfy₂_eq:fullCycleType y₂ = 1::ₘw::ₘ(w'+1)::ₘbr:=by
     rw [hfy₂,hfy₁_eq,_r]
   have hfz₂_eq:fullCycleType z₂ = 1::ₘv::ₘ(v'+1)::ₘcr:=by
     rw [hoLz₁_e₂,hfz₁_eq] at hfz₂
     exact add_right_cancel (by rw [hfz₂];simp only [← singleton_add];abel)
   set p₁ : Fin (d+2):=(0:Fin (d+1)).succ;set p₂ : Fin (d+2):=0;have hny₂ : ¬ y₂.SameCycle p₁ p₂ := _e y₁ 0;have hnz₁ : ¬ z₁.SameCycle e₂.succ 0:=_e z e₂;have hz₂_p₁ := hz₂_other (0:Fin (d+1)) hnz₁;have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
   have hoLy₂_p₁ : oL y₂ p₁ = w'+1:=by rw [(hy₂_succ 0).1,hoLy₁_0,hoe₁_y]
   have hoLz₂_p₁ : oL z₂ p₁ = 1:=by rw [hz₂_p₁.1,hoLz₁_0]
   have hoLz₂_p₂ : oL z₂ p₂ = v'+1:=by rw [hoLz₂_0,hoLz₁_e₂]
   rcases _aL hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃,htr₃,hfy₃,hfz₃⟩
   have hfy₃_eq:fullCycleType (y₂ * swap p₁ p₂)=w::ₘ(w'+2)::ₘbr:=by
     rw [hoLy₂_p₁,hoLy₂_0,hfy₂_eq] at hfy₃;have hpair:({w'+1,1}:Multiset ℕ)={w'+1}+{1}:=rfl;rw [hpair] at hfy₃
     exact add_right_cancel (by rw [hfy₃];simp only [← singleton_add];abel)
   have hfz₃_eq:fullCycleType (swap p₁ p₂ * z₂)=v::ₘ(v'+2)::ₘcr:=by
     rw [hoLz₂_p₁,hoLz₂_p₂,hfz₂_eq] at hfz₃;have hpair:({1,v'+1}:Multiset ℕ)={1}+{v'+1}:=rfl;rw [hpair] at hfz₃
     exact add_right_cancel (by rw [hfz₃,show 1+(v'+1)=v'+2 by omega];simp only [← singleton_add];abel)
   have hny₂_p1u : ¬ y₂.SameCycle p₁ u.succ.succ:=by
     intro hsc;have h1:y₁.SameCycle 0 u.succ:=((hy₂_succ 0).2 u.succ).mp hsc;exact (hy1_other u hny_e1u).2 (hy1_sc0.trans h1)
   have hny₂_p2u : ¬ y₂.SameCycle p₂ u.succ.succ:=fun h => _e y₁ u.succ h.symm;have hnz1_e2u : ¬ z₁.SameCycle e₂.succ u.succ:=fun h => hnz_e2u ((hoLz₁_succ e₂).2 u |>.mp h);have hnz₂_u:=hz₂_other u.succ hnz1_e2u
   have hnz₂_p1u : ¬ z₂.SameCycle p₁ u.succ.succ:=by
     intro hsc;have h1:=(_a3 z₁ e₂.succ 0 u.succ).mp hsc;exact _e z u h1.symm
   have hnz₂_p2u : ¬ z₂.SameCycle p₂ u.succ.succ:=fun h => hnz₂_u.2 (hz₂_sc0.trans h)
   have hoLy₃_u:oL (y₂ * swap p₁ p₂) u.succ.succ=w:=by
     rw [_K y₂ hny₂_p1u hny₂_p2u,(hy₂_succ u.succ).1,(hy1_other u hny_e1u).1,hyu]
   have hoLz₃_u:oL (swap p₁ p₂ * z₂) u.succ.succ=v:=by
     rw [_at z₂ hnz₂_p1u hnz₂_p2u,hnz₂_u.1,(hoLz₁_succ u).1,hzu]
   have hoLy₃_p2:oL (y₂ * swap p₁ p₂) p₂ = w'+2:=by
     have hsc:=(_f y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂));rw [← _b hsc,_M y₂ hny₂,hoLy₂_p₁,hoLy₂_0]
   have hoLz₃_p2:oL (swap p₁ p₂ * z₂) p₂ = v'+2:=by
     have hsc:=(_p z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂));rw [← _b hsc,_aq z₂ hnz₂,hoLz₂_p₁,hoLz₂_p₂];omega
   have hny₃_p2u : ¬ (y₂ * swap p₁ p₂).SameCycle p₂ u.succ.succ:=by
     intro hsc;have h1:=(_f y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂));rcases (_f y₂ hny₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
     · exact hny₂_p1u ha
     · exact hny₂_p2u hb
   have hnz₃_p2u : ¬ (swap p₁ p₂ * z₂).SameCycle p₂ u.succ.succ:=by
     intro hsc;have h1:=(_p z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂));rcases (_p z₂ hnz₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
     · exact hnz₂_p1u ha
     · exact hnz₂_p2u hb
   exact ⟨x₂,y₂ * swap p₁ p₂,swap p₁ p₂ * z₂,u.succ.succ,p₂,hxyz₃,htr₃,hfx₂_eq,hfy₃_eq,hfz₃_eq,
     hoLy₃_u,hoLz₃_u,hoLy₃_p2,hoLz₃_p2,hny₃_p2u,hnz₃_p2u⟩
 have hiter : ∀ k : ℕ,∃ (x y z:Perm (Fin (d+2+k))) (u e:Fin (d+2+k)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(f+2)::ₘMultiset.replicate (d+2+k - (f+2)) 1 ∧
     fullCycleType y=w::ₘ(w'+2+k)::ₘbr ∧
     fullCycleType z=v::ₘ(v'+2+k)::ₘcr ∧
     oL y u=w∧oL z u=v∧oL y e=w'+2+k∧oL z e=v'+2+k ∧
     ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u:=by
   intro k
   induction k with
   | zero => simpa using hstep0
   | succ k ih =>
     rcases ih with ⟨x,y,z,u,e,hxyz,htr,hfx,hfy,hfz,hyu,hzu,hye,hze,hny,hnz⟩
     rcases _bX hxyz htr e with
       ⟨hxyz',htr',hfx',hfy',hfz',hy_other,hy_same,hz_other,hz_same⟩
     have hfx_eq:fullCycleType (swap e.succ 0 * _i x * swap e.succ 0) =
         (f+2)::ₘMultiset.replicate (d+2+k+1 - (f+2)) 1:=by
       rw [hfx',hfx,cons_add]
       have hrep:Multiset.replicate (d+2+k - (f+2)) 1+{1} =
           Multiset.replicate (d+2+k+1 - (f+2)) 1:=by
         rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
       rw [hrep]
     have hfy_eq:fullCycleType (swap e.succ 0 * _i y)=w::ₘ(w'+2+(k+1))::ₘbr:=by
       rw [hye,hfy] at hfy'
       exact add_right_cancel (by rw [hfy',show w'+2+(k+1)=w'+2+k+1 by omega];simp only [← singleton_add];abel)
     have hfz_eq:fullCycleType (_i z * swap e.succ 0)=v::ₘ(v'+2+(k+1))::ₘcr:=by
       rw [hze,hfz] at hfz'
       exact add_right_cancel (by rw [hfz',show v'+2+(k+1)=v'+2+k+1 by omega];simp only [← singleton_add];abel)
     refine ⟨_,_,_,u.succ,e.succ,hxyz',htr',hfx_eq,hfy_eq,hfz_eq,
       (hy_other u hny).1.trans hyu,(hz_other u hnz).1.trans hzu,
       by rw [(hy_same e (SameCycle.refl _ _)).1,hye];omega,
       by rw [(hz_same e (SameCycle.refl _ _)).1,hze];omega,
       (hy_other u hny).2,(hz_other u hnz).2⟩
 rcases hiter t with ⟨x,y,z,u,_,hxyz,htr,hfx,hfy,hfz,hyu,hzu,_,_,_,_⟩;exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩

private lemma _ag {d d₂ f w w₂ : ℕ} {b_rem c b₂_rem c₂ : Multiset ℕ}
   (hf1:1≤ f) (hfd:f≤ d)
   (hr:_aF d f (w::ₘb_rem) c)
   {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
   (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
   (hfx₂ : fullCycleType x₂ = {d₂})
   (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
   (hfz₂ : fullCycleType z₂ = c₂)
   (hou₂ : oL y₂ u₂ = w₂) :
   _aF (d+d₂) (f+d₂) ((w+w₂)::ₘ(b_rem+b₂_rem)) (c+c₂):=by
 rcases hr with ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩;rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _a (hfy ▸ mem_cons_self w b_rem) with ⟨u₁,hu₁⟩;rcases _P hxyz htr hf1 hfx hg u₁ with ⟨e₁,he₁_y,he₁_x⟩;have hoe₁_y:oL y e₁ = w:=(_b he₁_y).symm.trans hu₁;have hoe₁_x:oL x (y e₁)=f:=(_b he₁_x).symm.trans hg;have hox₂ : oL x₂ (y₂ u₂)=d₂ := _v hfx₂ (y₂ u₂);set i₁ := finSumFinEquiv (Sum.inl e₁);set i₂ := finSumFinEquiv (Sum.inr u₂);set j₁ := finSumFinEquiv (Sum.inl (y e₁));set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂));have hnx : ¬ (_d x x₂).SameCycle j₁ j₂ := _l x x₂ (y e₁) (y₂ u₂);have hny : ¬ (_d y y₂).SameCycle i₁ i₂ := _l y y₂ e₁ u₂
 have hfx':fullCycleType (_d x x₂ * swap j₁ j₂) =
     (f+d₂)::ₘMultiset.replicate (d+d₂ - (f+d₂)) 1:=by
   have h:=_m (_d x x₂) hnx;rw [_n,_Q,_a0,hoe₁_x,hox₂,hfx,hfx₂] at h;have hpair:({f,d₂}:Multiset ℕ)={f}+{d₂}:=rfl
   rw [hpair] at h;rw [show d+d₂ - (f+d₂)=d - f by omega]
   exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 have hfy':fullCycleType (_d y y₂ * swap i₁ i₂)=(w+w₂)::ₘ(b_rem+b₂_rem):=by
   have h:=_m (_d y y₂) hny;rw [_n,_Q,_a0,hoe₁_y,hou₂,hfy,hfy₂] at h;have hpair:({w,w₂}:Multiset ℕ)={w}+{w₂}:=rfl;rw [hpair] at h
   exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 exact ⟨_d x x₂ * swap j₁ j₂,_d y y₂ * swap i₁ i₂,_d z z₂,
   _aQ hxyz hxyz₂ e₁ u₂,_aC hxyz hxyz₂ htr htr₂ e₁ u₂,
   hfx',hfy',by rw [_n,hfz,hfz₂]⟩

private lemma _ay {d d₂ f w v w' w₂ : ℕ}
   {br c b₂_rem c₂ : Multiset ℕ} (hf1:1≤ f) (hfd:f≤ d)
   (hr:_G d f (w::ₘw'::ₘbr) c w v)
   {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
   (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
   (hfx₂ : fullCycleType x₂ = {d₂}) (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
   (hfz₂ : fullCycleType z₂ = c₂) (hou₂ : oL y₂ u₂ = w₂) :
   _G (d+d₂) (f+d₂) (w::ₘ(w'+w₂)::ₘ(br+b₂_rem)) (c+c₂) w v:=by
 rcases hr with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩;rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩
 rcases _E y u (by rw [hyu,hfy]) with ⟨u₁,hny_u,hu₁⟩
 rcases _P hxyz htr hf1 hfx hg u₁ with ⟨e₁,he₁_y,he₁_x⟩;have hoe₁_y:oL y e₁ = w':=(_b he₁_y).symm.trans hu₁;have hoe₁_x:oL x (y e₁)=f:=(_b he₁_x).symm.trans hg;have hox₂ : oL x₂ (y₂ u₂)=d₂ := _v hfx₂ (y₂ u₂);set i₁ := finSumFinEquiv (Sum.inl e₁);set i₂ := finSumFinEquiv (Sum.inr u₂);set j₁ := finSumFinEquiv (Sum.inl (y e₁));set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂));set u':=finSumFinEquiv (Sum.inl u:Fin d ⊕ Fin d₂);have hnx : ¬ (_d x x₂).SameCycle j₁ j₂ := _l x x₂ (y e₁) (y₂ u₂);have hny : ¬ (_d y y₂).SameCycle i₁ i₂ := _l y y₂ e₁ u₂
 have hfx':fullCycleType (_d x x₂ * swap j₁ j₂) =
     (f+d₂)::ₘMultiset.replicate (d+d₂ - (f+d₂)) 1:=by
   have h:=_m (_d x x₂) hnx;rw [_n,_Q,_a0,hoe₁_x,hox₂,hfx,hfx₂] at h;have hpair:({f,d₂}:Multiset ℕ)={f}+{d₂}:=rfl
   rw [hpair] at h;rw [show d+d₂ - (f+d₂)=d - f by omega]
   exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 have hfy':fullCycleType (_d y y₂ * swap i₁ i₂)=w::ₘ(w'+w₂)::ₘ(br+b₂_rem):=by
   have h:=_m (_d y y₂) hny;rw [_n,_Q,_a0,hoe₁_y,hou₂,hfy,hfy₂] at h;have hpair:({w',w₂}:Multiset ℕ)={w'}+{w₂}:=rfl;rw [hpair] at h
   exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 have hny_u1 : ¬ (_d y y₂).SameCycle i₁ u':=fun h =>
   hny_u (he₁_y.trans ((_O y y₂ e₁ u).mp h)).symm
 have hny_u2 : ¬ (_d y y₂).SameCycle i₂ u':=fun h =>
   _l y y₂ u u₂ h.symm
 exact ⟨_d x x₂ * swap j₁ j₂,_d y y₂ * swap i₁ i₂,_d z z₂,u',
   _aQ hxyz hxyz₂ e₁ u₂,_aC hxyz hxyz₂ htr htr₂ e₁ u₂,
   hfx',hfy',by rw [_n,hfz,hfz₂],
   by rw [_K (_d y y₂) hny_u1 hny_u2,_Q,hyu],
   by rw [_Q,hzu]⟩

private lemma _b9 :
   ∃ (x y z:Perm (Fin 4)) (u:Fin 4),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={4}∧fullCycleType y=4::ₘ0∧fullCycleType z={2,2}∧oL y u=4:=by
 let x:Perm (Fin 4):=_s [[0,1,2,3]];let y:Perm (Fin 4):=_s [[0,1,2,3]];let z:Perm (Fin 4):=_s [[0,2],[1,3]]
 have hfx:fullCycleType x={4}:=by
   have hc:=_D ([[0,1,2,3]]:List (List (Fin 4))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,x,hc];decide
 refine ⟨x,y,z,0,Equiv.ext (fun v => by fin_cases v <;> decide),
   _a9 (fun k => by fin_cases k <;> decide),
   hfx,hfx,?_,_v hfx 0⟩
 have hc:=_D ([[0,2],[1,3]]:List (List (Fin 4))) (by decide) (by decide) (by decide)
 simp only [fullCycleType,z,hc];decide

private lemma _bV :
   ∃ (x y z:Perm (Fin 6)) (u:Fin 6),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={6}∧fullCycleType y=2::ₘ{4}∧fullCycleType z={2,2,2}∧oL y u=2:=by
 let x:Perm (Fin 6):=_s [[0,1,2,3,4,5]];let y:Perm (Fin 6):=_s [[0,3],[1,2,4,5]];let z:Perm (Fin 6):=_s [[0,4],[1,3],[2,5]]
 refine ⟨x,y,z,0,Equiv.ext (fun v => by fin_cases v <;> decide),
   _a9 (fun k => by fin_cases k <;> decide),
   ?_,?_,?_,_a4 (by decide) (by decide)⟩
 · have hc:=_D ([[0,1,2,3,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,x,hc];decide
 · have hc:=_D ([[0,3],[1,2,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,y,hc];decide
 · have hc:=_D ([[0,4],[1,3],[2,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,z,hc];decide

private lemma _bW :
   ∃ (x y z:Perm (Fin 8)) (u:Fin 8),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={8}∧fullCycleType y=2::ₘ{3,3}∧fullCycleType z={2,2,2,2}∧oL y u=2:=by
 let x:Perm (Fin 8):=_s [[0,1,2,3,4,5,6,7]];let y:Perm (Fin 8):=_s [[0,3,5],[1,4,7],[2,6]];let z:Perm (Fin 8):=_s [[0,4],[1,5],[2,7],[3,6]]
 refine ⟨x,y,z,2,Equiv.ext (fun v => by fin_cases v <;> decide),
   _a9 (fun k => by fin_cases k <;> decide),
   ?_,?_,?_,_a4 (by decide) (by decide)⟩
 · have hc:=_D ([[0,1,2,3,4,5,6,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,x,hc];decide
 · have hc:=_D ([[0,3,5],[1,4,7],[2,6]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,y,hc];decide
 · have hc:=_D ([[0,4],[1,5],[2,7],[3,6]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,z,hc];decide

private lemma _cq:_G 5 5 {2,3} {3,2} 2 3:=by
 let x:Perm (Fin 5):=_s [[0,1,2,3,4]];let y:Perm (Fin 5):=_s [[0,2],[1,3,4]];let z:Perm (Fin 5):=_s [[0,3],[1,2,4]]
 have hxyz:x * y * z=1:=Equiv.ext (fun v => by fin_cases v <;> decide)
 have htr:Transitive x y z:=_a9 (fun k => by fin_cases k <;> decide)
 have hfx:fullCycleType x=5::ₘMultiset.replicate (5 - 5) 1:=by
   have hc:=_D ([[0,1,2,3,4]]:List (List (Fin 5))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,x,hc];decide
 have hfy:fullCycleType y={2,3}:=by
   have hc:=_D ([[0,2],[1,3,4]]:List (List (Fin 5))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,y,hc];decide
 have hfz:fullCycleType z={3,2}:=by
   have hc:=_D ([[0,3],[1,2,4]]:List (List (Fin 5))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,z,hc];decide
 have hy2:oL y 2=2:=_a4 (by decide) (by decide)
 have hz2:oL z 2=3:=by
   have hmem:oL z 2 ∈ ({3,2}:Multiset ℕ):=hfz ▸ _a6 z 2
   have hne2:oL z 2≠ 2:=by
     intro h2
     have hsub:({2,z 2}:Finset (Fin 5)) ⊆ _C z 2:=by
       intro v hv;simp only [mem_insert,mem_singleton] at hv;rcases hv with hv | hv
       · rw [hv];exact _aV z 2
       · rw [hv];exact _k.mpr ⟨1,by simp⟩
     have hne:(2:Fin 5)≠ z 2:=by decide
     have heq:({2,z 2}:Finset (Fin 5))=_C z 2 :=
       eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne];exact le_of_eq h2)
     have hz22:z (z 2) ∈ ({2,z 2}:Finset (Fin 5)):=by
       rw [heq];exact _k.mpr ⟨2,by simp [pow_two]⟩
     have hne_a:z (z 2)≠ 2:=by decide
     have hne_b:z (z 2)≠ z 2:=by decide
     simp only [mem_insert,mem_singleton] at hz22;exact hz22.elim hne_a hne_b
   simp at hmem;omega
 exact ⟨x,y,z,2,hxyz,htr,hfx,hfy,hfz,hy2,hz2⟩

private lemma _c4:_G 6 6 {2,2,2} {3,3} 2 3:=by
 let x:Perm (Fin 6):=_s [[0,1,2,3,4,5]];let y:Perm (Fin 6):=_s [[0,3],[1,4],[2,5]];let z:Perm (Fin 6):=_s [[0,2,4],[1,3,5]]
 have hxyz:x * y * z=1:=Equiv.ext (fun v => by fin_cases v <;> decide)
 have htr:Transitive x y z:=_a9 (fun k => by fin_cases k <;> decide)
 have hfx:fullCycleType x=6::ₘMultiset.replicate (6 - 6) 1:=by
   have hc:=_D ([[0,1,2,3,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,x,hc];decide
 have hfy:fullCycleType y={2,2,2}:=by
   have hc:=_D ([[0,3],[1,4],[2,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,y,hc];decide
 have hfz:fullCycleType z={3,3}:=by
   have hc:=_D ([[0,2,4],[1,3,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,z,hc];decide
 have hy0:oL y 0=2:=_a4 (by decide) (by decide)
 have hz0:oL z 0=3:=by
   have hmem:oL z 0 ∈ ({3,3}:Multiset ℕ):=hfz ▸ _a6 z 0;simp at hmem;omega
 exact ⟨x,y,z,0,hxyz,htr,hfx,hfy,hfz,hy0,hz0⟩

private lemma _aP {d f v : ℕ} {b cr:Multiset ℕ}
   (hf1:1≤ f) (hfd:f≤ d) (hr:_aF d f b (v::ₘcr)) :
   _G (d+1) (f+1) (1::ₘb) ((v+1)::ₘcr) 1 (v+1):=by
 rcases hr with ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩;rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _a (hfz ▸ mem_cons_self v cr) with ⟨u₀,hu₀⟩;rcases _ab hxyz htr hf1 hfx hg u₀ with ⟨e,hez,hex⟩;have hoe_z:oL z e=v:=(_b hez).symm.trans hu₀;have hoe_x:oL x (y e)=f:=(_b hex).symm.trans hg;rcases _aT hxyz htr e with ⟨hxyz',htr',hfx',hfy',hfz',hoLy0,hoLz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_i x * swap (y e).succ 0) =
     (f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
   rw [hoe_x,hfx] at hfx';rw [show d+1 - (f+1)=d - f by omega]
   exact add_right_cancel (by rw [hfx'];simp only [← singleton_add];abel)
 have hfy_eq:fullCycleType (_i y)=1::ₘb:=by rw [hfy',hfy,_r]
 have hfz_eq:fullCycleType (swap e.succ 0 * _i z)=(v+1)::ₘcr:=by
   rw [hoe_z,hfz] at hfz'
   exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
 exact ⟨_,_,_,0,hxyz',htr',hfx_eq,hfy_eq,hfz_eq,hoLy0,by rw [hoLz0,hoe_z]⟩

private lemma _ar {d f w v v' : ℕ} {br cr:Multiset ℕ}
   (hf1:1≤ f) (hfd:f≤ d) (hr:_G d f (w::ₘbr) (v::ₘv'::ₘcr) w v) :
   _G (d+1) (f+1) (w::ₘ1::ₘbr) (v::ₘ(v'+1)::ₘcr) w v:=by
 rcases hr with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩;rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩
 rcases _E z u (by rw [hzu,hfz]) with ⟨u₀,hnz_u,hu₀⟩
 rcases _ab hxyz htr hf1 hfx hg u₀ with ⟨e,hez,hex⟩;have hoe_z:oL z e=v':=(_b hez).symm.trans hu₀;have hoe_x:oL x (y e)=f:=(_b hex).symm.trans hg;have hnz_eu : ¬ z.SameCycle e u:=fun h => hnz_u (hez.trans h).symm;rcases _aT hxyz htr e with ⟨hxyz',htr',hfx',hfy',hfz',_,_,_,hz_other,_,hy_succ⟩
 have hfx_eq:fullCycleType (_i x * swap (y e).succ 0) =
     (f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
   rw [hoe_x,hfx] at hfx';rw [show d+1 - (f+1)=d - f by omega]
   exact add_right_cancel (by rw [hfx'];simp only [← singleton_add];abel)
 have hfy_eq:fullCycleType (_i y)=w::ₘ1::ₘbr:=by
   rw [hfy',hfy,_r,cons_swap]
 have hfz_eq:fullCycleType (swap e.succ 0 * _i z)=v::ₘ(v'+1)::ₘcr:=by
   rw [hoe_z,hfz] at hfz'
   exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
 exact ⟨_,_,_,u.succ,hxyz',htr',hfx_eq,hfy_eq,hfz_eq,
   (hy_succ u).1.trans hyu,(hz_other u hnz_eu).1.trans hzu⟩

private lemma _c5 {d f w : ℕ} {br c:Multiset ℕ}
   (hf1:1≤ f) (hfd:f≤ d) (hr:_aF d f (w::ₘbr) c) :
   _aF (d+2) (f+1) ((w+2)::ₘbr) (2::ₘc):=by
 have h1:=_Y (_aP hf1 hfd (_bc hr))
 have h2:=_aB 1 (by omega) h1
 rcases h2 with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
 exact ⟨x,y,z,hxyz,htr,hfx,by simpa [add_assoc] using hfy,by simpa using hfz⟩

private lemma _bC {d f w v w' : ℕ} {br cr:Multiset ℕ}
   (hf1:1≤ f) (hfd:f≤ d) (hr:_G d f (w::ₘw'::ₘbr) (v::ₘcr) w v) :
   _G (d+2) (f+1) (w::ₘ(w'+2)::ₘbr) (v::ₘ2::ₘcr) w v:=by
 rcases hr with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩;rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩
 rcases _E y u (by rw [hyu,hfy]) with ⟨u₀,hny_u,hu₀⟩
 rcases _P hxyz htr hf1 hfx hg u₀ with ⟨e,hey,hex⟩;have hoe_y:oL y e=w':=(_b hey).symm.trans hu₀;have hoe_x:oL x (y e)=f:=(_b hex).symm.trans hg;have hny_eu : ¬ y.SameCycle e u:=fun h => hny_u (hey.trans h).symm
 rcases _by hxyz htr e with
   ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,hy1_sc0,hy1_other,_,hz1_succ⟩
 set x₁ := _i x * swap (y e).succ (0:Fin (d+1));set y₁ := _i y * swap e.succ (0:Fin (d+1));set z₁ := _i z
 have hfx₁_eq:fullCycleType x₁ = (f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
   rw [hoe_x,hfx] at hfx₁;rw [show d+1 - (f+1)=d - f by omega]
   exact add_right_cancel (by rw [hfx₁];simp only [← singleton_add];abel)
 have hfy₁_eq:fullCycleType y₁ = w::ₘ(w'+1)::ₘbr:=by
   rw [hoe_y,hfy] at hfy₁
   exact add_right_cancel (by rw [hfy₁];simp only [← singleton_add];abel)
 have hfz₁_eq:fullCycleType z₁ = 1::ₘv::ₘcr:=by rw [hfz₁,hfz,_r]
 have hny1 : ¬ y₁.SameCycle 0 u.succ:=fun h => (hy1_other u hny_eu).2 (hy1_sc0.trans h);have hnz1 : ¬ z₁.SameCycle 0 u.succ:=fun h => _e z u h.symm
 rcases _bX hxyz₁ htr₁ 0 with
   ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hy2_other,_,hz2_other,_⟩
 have hfx₂_eq:fullCycleType (swap (0:Fin (d+1)).succ 0 * _i x₁ * swap (0:Fin (d+1)).succ 0) =
     (f+1)::ₘMultiset.replicate (d+2 - (f+1)) 1:=by
   rw [hfx₂,hfx₁_eq,cons_add]
   have hrep:Multiset.replicate (d+1 - (f+1)) 1+{1}=Multiset.replicate (d+2 - (f+1)) 1:=by
     rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
   rw [hrep]
 have hfy₂_eq:fullCycleType (swap (0:Fin (d+1)).succ 0 * _i y₁)=w::ₘ(w'+2)::ₘbr:=by
   rw [hy1_0,hoe_y,hfy₁_eq] at hfy₂
   exact add_right_cancel (by rw [hfy₂,show w'+1+1=w'+2 by omega];simp only [← singleton_add];abel)
 have hfz₂_eq:fullCycleType (_i z₁ * swap (0:Fin (d+1)).succ 0)=v::ₘ2::ₘcr:=by
   rw [hz1_0,hfz₁_eq] at hfz₂
   exact add_right_cancel (by rw [hfz₂];simp only [← singleton_add];abel)
 exact ⟨_,_,_,u.succ.succ,hxyz₂,htr₂,hfx₂_eq,hfy₂_eq,hfz₂_eq,
   (hy2_other u.succ hny1).1.trans ((hy1_other u hny_eu).1.trans hyu),
   (hz2_other u.succ hnz1).1.trans ((hz1_succ u).1.trans hzu)⟩

private lemma _cm {d f v : ℕ} {br cr:Multiset ℕ}
   (hf1:1≤ f) (hfd:f≤ d) (hv4:4≤ v)
   (hr:_aF d f br (1::ₘ(v - 3)::ₘcr)) :
   _G (d+2) (f+2) (2::ₘbr) (v::ₘcr) 2 v:=by
 rcases hr with ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩;rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _a (hfz ▸ mem_cons_self 1 _) with ⟨u₁,hu₁⟩;rcases _ab hxyz htr hf1 hfx hg u₁ with ⟨e₁,he₁_z,he₁_x⟩;have hoe₁_z:oL z e₁ = 1:=(_b he₁_z).symm.trans hu₁;have hoe₁_x:oL x (y e₁)=f:=(_b he₁_x).symm.trans hg
 rcases _aT hxyz htr e₁ with
   ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,_,_,_⟩
 set x₁ := _i x * swap (y e₁).succ (0:Fin (d+1));set y₁ := _i y;set z₁ := swap e₁.succ (0:Fin (d+1)) * _i z
 have hfx₁_eq:fullCycleType x₁ = (f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
   rw [hoe₁_x,hfx] at hfx₁;rw [show d+1 - (f+1)=d - f by omega]
   exact add_right_cancel (by rw [hfx₁];simp only [← singleton_add];abel)
 have hfy₁_eq:fullCycleType y₁ = 1::ₘbr:=by rw [hfy₁,hfy,_r]
 have hfz₁_eq:fullCycleType z₁ = 2::ₘ(v - 3)::ₘcr:=by
   rw [hoe₁_z,hfz] at hfz₁
   exact add_right_cancel (by rw [hfz₁];simp only [← singleton_add];abel)
 have hz1_0_eq:oL z₁ 0=2:=by rw [hz1_0,hoe₁_z]
 rcases _a (hfx₁_eq ▸ mem_cons_self (f+1) _) with ⟨g₁,hg₁⟩
 rcases _E z₁ 0 (by rw [hz1_0_eq,hfz₁_eq]) with ⟨u₂,hnz₁_0,hu₂⟩
 rcases _ab hxyz₁ htr₁ (by omega) hfx₁_eq hg₁ u₂ with ⟨e₂,he₂_z,he₂_x⟩
 have hoe₂_z:oL z₁ e₂ = v - 3:=(_b he₂_z).symm.trans hu₂;have hoe₂_x:oL x₁ (y₁ e₂)=f+1:=(_b he₂_x).symm.trans hg₁;have hnz₁_e20 : ¬ z₁.SameCycle e₂ 0:=fun h => hnz₁_0 (he₂_z.trans h).symm
 rcases _aT hxyz₁ htr₁ e₂ with
   ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hy2_0,hz2_0,hz2_sc0,hz2_other,_,hy2_succ⟩
 set x₂ := _i x₁ * swap (y₁ e₂).succ (0:Fin (d+2));set y₂ := _i y₁;set z₂ := swap e₂.succ (0:Fin (d+2)) * _i z₁
 have hfx₂_eq:fullCycleType x₂ = (f+2)::ₘMultiset.replicate (d+2 - (f+2)) 1:=by
   rw [hoe₂_x,hfx₁_eq] at hfx₂;rw [show d+2 - (f+2)=d+1 - (f+1) by omega]
   exact add_right_cancel (by rw [hfx₂];simp only [← singleton_add];abel)
 have hfy₂_eq:fullCycleType y₂ = 1::ₘ1::ₘbr:=by rw [hfy₂,hfy₁_eq,_r]
 have hfz₂_eq:fullCycleType z₂ = 2::ₘ(v - 2)::ₘcr:=by
   rw [hoe₂_z,hfz₁_eq] at hfz₂
   exact add_right_cancel (by rw [hfz₂,show v - 3+1=v - 2 by omega];simp only [← singleton_add];abel)
 set p₁ : Fin (d+2):=(0:Fin (d+1)).succ;set p₂ : Fin (d+2):=0;have hny₂ : ¬ y₂.SameCycle p₁ p₂ := _e y₁ 0;have hz₂_p₁ := hz2_other 0 hnz₁_e20;have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz2_sc0.trans hsc.symm)
 have hoLy₂_p₁ : oL y₂ p₁ = 1:=by rw [(hy2_succ 0).1,hy1_0]
 have hoLz₂_p₁ : oL z₂ p₁ = 2:=by rw [hz₂_p₁.1,hz1_0_eq]
 have hoLz₂_p₂ : oL z₂ p₂ = v - 2:=by rw [hz2_0,hoe₂_z];omega
 rcases _aL hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃,htr₃,hfy₃,hfz₃⟩
 have hfy₃_eq:fullCycleType (y₂ * swap p₁ p₂)=2::ₘbr:=by
   rw [hoLy₂_p₁,hy2_0,hfy₂_eq] at hfy₃;have hpair:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [hpair] at hfy₃
   exact add_right_cancel (by rw [hfy₃];simp only [← singleton_add];abel)
 have hfz₃_eq:fullCycleType (swap p₁ p₂ * z₂)=v::ₘcr:=by
   rw [hoLz₂_p₁,hoLz₂_p₂,hfz₂_eq] at hfz₃;have hpair:({2,v - 2}:Multiset ℕ)={2}+{v - 2}:=rfl;rw [hpair] at hfz₃
   exact add_right_cancel (by rw [hfz₃,show 2+(v - 2)=v by omega];simp only [← singleton_add];abel)
 have hoLy₃_0:oL (y₂ * swap p₁ p₂) p₂ = 2:=by
   have hsc:=(_f y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂));rw [← _b hsc,_M y₂ hny₂,hoLy₂_p₁,hy2_0]
 have hoLz₃_0:oL (swap p₁ p₂ * z₂) p₂ = v:=by
   have hsc:=(_p z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂));rw [← _b hsc,_aq z₂ hnz₂,hoLz₂_p₁,hoLz₂_p₂];omega
 exact ⟨x₂,y₂ * swap p₁ p₂,swap p₁ p₂ * z₂,p₂,hxyz₃,htr₃,hfx₂_eq,hfy₃_eq,hfz₃_eq,
   hoLy₃_0,hoLz₃_0⟩

private lemma _b8 {b:Multiset ℕ}
   (hbpos : ∀ x ∈ b,1≤ x) (hb_le4 : ∀ x ∈ b,x≤ 4) :
   b.card=b.count 1+b.count 2+b.count 3+b.count 4 ∧
   b.sum=b.count 1+2 * b.count 2+3 * b.count 3+4 * b.count 4:=by
 have hpart:=(Multiset.filter_add_not (2≤ ·) b).symm
 have hlt:b.filter (fun x => ¬ 2≤ x)=Multiset.replicate (b.count 1) 1:=by
   ext x;rw [count_filter,count_replicate]
   by_cases hx1:x=1
   · subst hx1;simp
   · simp only [if_neg (Ne.symm hx1)]
     split_ifs with hx2
     · rfl
     · exact count_eq_zero.mpr (fun hm => by have:=hbpos x hm;omega)
 rcases _bq
     (fun x hx => (Multiset.mem_filter.mp hx).2)
     (fun x hx => hb_le4 x (Multiset.mem_filter.mp hx).1) with ⟨hge_c,hge_s⟩
 have hcnt_f : ∀ v,2≤ v→ (b.filter (2≤ ·)).count v=b.count v:=fun v hv => by
   rw [count_filter];simp [hv]
 rw [hcnt_f 2 (by decide),hcnt_f 3 (by decide),hcnt_f 4 (by decide)] at hge_c hge_s
 have hc_eq:=congrArg Multiset.card hpart;have hs_eq:=congrArg Multiset.sum hpart;rw [hlt] at hc_eq hs_eq
 simp only [card_add,card_replicate,sum_add,
   sum_replicate,smul_eq_mul,mul_one] at hc_eq hs_eq
 rw [hge_c] at hc_eq;rw [hge_s] at hs_eq
 exact ⟨by omega,by omega⟩

private lemma _ba (h : ℕ) :
   ∀ {d f : ℕ} {c:Multiset ℕ},
   1≤ f→ f≤ d→ c≠ 0→ (∀ y ∈ c,1≤ y)→ c.sum=d →
   1+c.card+2 * h=f+1→ _aF d f {d} c:=by
 induction h with
 | zero =>
   intro d f c hf1 hfd hc0 hcpos hcsum hrh
   have hg_le:({d}+c).gcd * c.card≤ d:=by
     have hge : ∀ y ∈ c,({d}+c).gcd≤ y:=fun y hy =>
       _a7 (hcpos y hy) (gcd_dvd (mem_add.mpr (Or.inr hy)))
     have:=_h hge;rw [hcsum,mul_comm] at this;exact this
   have hmt:=_W (({d}:Multiset ℕ).card+c.card) rfl (by simp) hc0
     (by intro x hx;rw [Multiset.mem_singleton.mp hx];omega) hcpos (by simp) hcsum
     (by simp only [card_singleton];simpa [show 1+c.card - 1=c.card by omega] using hg_le)
   exact _R rfl (by simp only [card_singleton];omega) (_ac hmt)
 | succ h ih =>
   intro d f c hf1 hfd hc0 hcpos hcsum hrh
   by_cases hge3 : ∃ v ∈ c,3≤ v
   · rcases hge3 with ⟨v,hv_mem,hv3⟩;obtain ⟨cr,rfl⟩:=exists_cons_of_mem hv_mem
     have hc'pos : ∀ y ∈ (v - 2)::ₘcr,1≤ y:=fun y hy => by
       rcases mem_cons.mp hy with rfl | hy';· omega
       · exact hcpos y (mem_cons_of_mem hy')
     have hc'sum:((v - 2)::ₘcr).sum=d - 2:=by
       rw [sum_cons] at hcsum ⊢;omega
     have hprev:=ih (d:=d - 2) (f:=f - 2) (c:=(v - 2)::ₘcr)
       (by rw [card_cons] at hrh;omega) (by omega) (by simp) hc'pos hc'sum
       (by rw [card_cons] at hrh ⊢;omega)
     have hl:=_a8 (d:=d - 2) (f:=f - 2) (w:=d - 2) (v:=v - 2) (b_rem:=0) (c_rem:=cr)
       (by rw [card_cons] at hrh;omega) (by omega) hprev
     rcases hl with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
     have hd2:d - 2+2=d:=by rw [sum_cons] at hcsum;omega
     have hf2:f - 2+2=f:=by rw [card_cons] at hrh;omega
     have hv2:v - 2+2=v:=by omega
     exact _R hd2 hf2 ⟨x,y,z,hxyz,htr,hfx,by simpa [hd2] using hfy,by simpa [hv2] using hfz⟩
   · push Not at hge3
     have hcle2 : ∀ y ∈ c,y≤ 2:=fun y hy => by have:=hge3 y hy;omega
     have hcs:=_b2 hcpos hcle2
     have hk2:2≤ c.count 2:=by clear * - hcs hcsum hfd hrh;omega
     rcases _j (m:=c) (v:=2) (k:=2) hk2 with ⟨c',hc'_eq⟩
     have hc'_card:c'.card+2=c.card:=by
       have:=congrArg Multiset.card hc'_eq;simp only [card_add,card_replicate] at this;omega
     have hc'_sum:c'.sum+4=d:=by
       have:=congrArg Multiset.sum hc'_eq;rw [hcsum] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     by_cases hc'0:c'=0
     · subst hc'0
       have hd4:d=4:=by simpa using hc'_sum.symm
       have hf4:f=4:=by
         have:c.card=2:=by simpa using hc'_card.symm
         clear * - hfd hrh hd4 this;omega
       rcases _b9 with ⟨x₂,y₂,z₂,_,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_⟩
       have hrep:c={2,2}:=by simpa using hc'_eq
       exact _R hd4.symm hf4.symm ⟨x₂,y₂,z₂,hxyz₂,htr₂,by simpa using hfx₂,
         by simpa [hd4] using hfy₂,hrep ▸ hfz₂⟩
     · have hc'pos : ∀ y ∈ c',1≤ y:=fun y hy => hcpos y (hc'_eq ▸ mem_add.mpr (Or.inr hy));have hc'c1:1≤ c'.card:=card_pos.mpr hc'0
       have hprev:=ih (d:=d - 4) (f:=f - 4) (c:=c')
         (by clear * - hrh hc'_card hc'c1;omega) (by clear * - hfd hrh hc'_card hc'c1 hc'_sum;omega)
         hc'0 hc'pos (by omega) (by clear * - hrh hc'_card;omega)
       rcases _b9 with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
       have hgl:=_ag (d:=d - 4) (f:=f - 4) (w:=d - 4) (b_rem:=0)
         (by clear * - hrh hc'_card hc'c1;omega)
         (by clear * - hfd hrh hc'_card hc'c1 hc'_sum;omega) hprev
         u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
       have hd4:d - 4+4=d:=by omega
       have hf4:f - 4+4=f:=by clear * - hrh hc'_card hc'c1;omega
       have hrep2:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl;have hres:=_R hd4 hf4 hgl;rw [hd4,add_zero,add_comm c',← hrep2,← hc'_eq] at hres;exact hres

private lemma _cb :
   ∀ (d : ℕ) {f : ℕ} {b c:Multiset ℕ},
   2≤ f→ f≤ d→ 1≤ b.card→ 1≤ c.card →
   (∀ x ∈ b,1≤ x)→ (∀ y ∈ c,1≤ y∧y≤ 2) →
   b.sum=d→ c.sum=d →
   b.card+c.card+2=f+1→ _aF d f b c:=by
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih =>
   intro f b c hf2 hfd hb1 hc1 hbpos hc12 hbsum hcsum hrh
   by_cases hbc1:b.card=1∨c.card=1
   · rcases hbc1 with hb_eq1 | hc_eq1
     · rcases card_eq_one.mp hb_eq1 with ⟨w,rfl⟩
       have hwd:w=d:=by simpa using hbsum
       subst hwd
       exact _ba 1 (by omega) hfd (card_pos.mp (by omega))
         (fun y hy => (hc12 y hy).1) hcsum (by simpa using hrh)
     · rcases card_eq_one.mp hc_eq1 with ⟨v,rfl⟩
       have hvd:v=d:=by simpa using hcsum
       subst hvd
       exact _bc (_ba 1 (by omega) hfd (card_pos.mp (by omega))
         hbpos hbsum (by simpa [add_comm] using hrh))
   · have hb2:2≤ b.card:=by omega
     have hc2:2≤ c.card:=by omega
     have hcs:=_b2 (fun y hy => (hc12 y hy).1) (fun y hy => (hc12 y hy).2)
     have hk_eq:c.count 2=b.card+(d - f)+1:=by clear * - hcs hcsum hfd hrh;omega

     by_cases hodd : ∃ u ∈ b+c,Odd u
     ·
       by_cases h5 : ∃ w ∈ b,5≤ w
       · rcases h5 with ⟨w,hw_mem,hw5⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem hw_mem
         have hk3:3≤ c.count 2:=by clear * - hk_eq hb2;omega
         rcases _j (m:=c) (v:=2) (k:=2) (by omega) with ⟨c',hc'_eq⟩
         have h2c':2 ∈ c':=count_pos.mp (by
           have:=congrArg (Multiset.count 2) hc'_eq
           simp only [count_add,count_replicate_self] at this;omega)
         have hodd' : ∃ u ∈ ((w - 4)::ₘbr)+c',Odd u:=by
           rcases hodd with ⟨u,hu_mem,hu_odd⟩;rcases mem_add.mp hu_mem with hub | huc
           · rcases mem_cons.mp hub with huw | hub'
             · rw [huw] at hu_odd
               exact ⟨w - 4,mem_add.mpr (Or.inl (mem_cons_self _ _)),
                 by rcases hu_odd with ⟨m,hm⟩;exact ⟨m - 2,by omega⟩⟩
             · exact ⟨u,mem_add.mpr (Or.inl (mem_cons_of_mem hub')),hu_odd⟩
           · rw [hc'_eq] at huc;rcases mem_add.mp huc with h2 | huc'
             · have:=(mem_replicate.mp h2).2;rcases hu_odd with ⟨m,hm⟩;omega
             · exact ⟨u,mem_add.mpr (Or.inr huc'),hu_odd⟩
         have hgcd1:(((w - 4)::ₘbr)+c').gcd=1:=by
           rcases hodd' with ⟨u,hu_m,hu_o⟩;exact _ao (mem_add.mpr (Or.inr h2c')) hu_m hu_o
         have hc'_card:c'.card+2=c.card:=by
           have:=congrArg Multiset.card hc'_eq;simp only [card_add,card_replicate] at this;omega
         have hc'_sum:c'.sum+4=d:=by
           have:=congrArg Multiset.sum hc'_eq;rw [hcsum] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
         have hmt:=_W (((w - 4)::ₘbr).card+c'.card) (d:=d - 4) rfl
           (by simp) (_S h2c')
           (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (mem_cons_of_mem hx')))
           (fun y hy => (hc12 y (hc'_eq ▸ mem_add.mpr (Or.inr hy))).1)
           (by rw [sum_cons] at hbsum ⊢;omega) (by omega)
           (by rw [hgcd1,one_mul,card_cons] at *;clear * - hrh hc'_card hfd hc'_sum;omega)
         rcases _b9 with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
         have hr0:_aF (d - 4) (f - 4) ((w - 4)::ₘbr) c' :=
           _R rfl (by rw [card_cons] at hrh ⊢;clear * - hrh hc'_card;omega)
             (_ac hmt)
         have hgl:=_ag (d:=d - 4) (f:=f - 4)
           (by clear * - hrh hb2 hcs hk_eq;omega)
           (by clear * - hfd hrh hb2 hcs hk_eq;omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
         have hres:=_R (d':=d) (f':=f) (by omega) (by clear * - hrh hb2 hcs hk_eq;omega) hgl
         have hrep2:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl
         rw [show w - 4+4=w by omega,add_zero,add_comm c',← hrep2,← hc'_eq] at hres
         exact hres
       · push Not at h5
         have hble4 : ∀ x ∈ b,x≤ 4:=fun x hx => by have:=h5 x hx;omega
         have hb_cs:=_b8 hbpos hble4
         have hbal:2 * b.count 4+b.count 3=b.count 1+2 * (d - f)+2+c.count 1:=by
           clear * - hb_cs hbsum hcs hcsum hk_eq;omega

         by_cases hb3:3≤ b.count 3
         · rcases _j (m:=b) (v:=3) (k:=3) hb3 with ⟨br,hbr_eq⟩
           have hk4:4≤ c.count 2:=by
             have:3≤ b.card:=by clear * - hb_cs hb3;omega
             clear * - hk_eq this;omega
           rcases _j (m:=c) (v:=2) (k:=4) hk4 with ⟨c',hc'_eq⟩
           have hbr_card:br.card+3=b.card:=by
             have:=congrArg Multiset.card hbr_eq;simp only [card_add,card_replicate] at this;omega
           have hbr_sum:br.sum+9=d:=by
             have:=congrArg Multiset.sum hbr_eq;rw [hbsum] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
           have hc'_card:c'.card+4=c.card:=by
             have:=congrArg Multiset.card hc'_eq;simp only [card_add,card_replicate] at this;omega
           have hc'_sum:c'.sum+8=d:=by
             have:=congrArg Multiset.sum hc'_eq;rw [hcsum] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
           have hc'_ne:c'≠ 0:=by intro h0;subst h0;simp at hc'_sum;omega
           have hc'_c1:1≤ c'.card:=card_pos.mpr hc'_ne
           have hgcd1:((1::ₘbr)+c').gcd=1 :=
             _V (mem_add.mpr (Or.inl (mem_cons_self 1 br)))
           have hmt:=_W ((1::ₘbr).card+c'.card) (d:=d - 8) rfl
             (by simp) hc'_ne
             (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ mem_add.mpr (Or.inr hx'))))
             (fun y hy => (hc12 y (hc'_eq ▸ mem_add.mpr (Or.inr hy))).1)
             (by rw [sum_cons];omega) (by omega)
             (by rw [hgcd1,one_mul,card_cons];clear * - hrh hbr_card hc'_card hfd hbr_sum;omega)
           rcases _bW with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
           have hr0:_aF (d - 8) (f - 8) (1::ₘbr) c' :=
             _R rfl (by rw [card_cons];clear * - hrh hbr_card hc'_card;omega)
               (_ac hmt)
           have hgl:=_ag (d:=d - 8) (f:=f - 8)
             (by clear * - hrh hbr_card hc'_card hc'_c1;omega)
             (by clear * - hfd hrh hbr_card hc'_card hbr_sum;omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
           have hres:=_R (d':=d) (f':=f) (by omega)
             (by clear * - hrh hbr_card hc'_card hc'_c1;omega) hgl
           have hrep3:Multiset.replicate 3 3=(3::ₘ({3,3}:Multiset ℕ)):=rfl;have hrep4:Multiset.replicate 4 2=({2,2,2,2}:Multiset ℕ):=rfl
           rw [show (1+2)::ₘ(br+{3,3})=b by rw [hbr_eq,hrep3];simp only [← singleton_add];abel,
             show c'+{2,2,2,2}=c by rw [add_comm,← hrep4,← hc'_eq]] at hres
           exact hres

         · by_cases hb4:2≤ b.count 4
           · rcases _j (m:=b) (v:=4) (k:=2) hb4 with ⟨br,hbr_eq⟩
             have hk3:3≤ c.count 2:=by clear * - hk_eq hb2;omega
             rcases _j (m:=c) (v:=2) (k:=3) hk3 with ⟨c',hc'_eq⟩
             have hbr_card:br.card+2=b.card:=by
               have:=congrArg Multiset.card hbr_eq;simp only [card_add,card_replicate] at this;omega
             have hbr_sum:br.sum+8=d:=by
               have:=congrArg Multiset.sum hbr_eq;rw [hbsum] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
             have hc'_card:c'.card+3=c.card:=by
               have:=congrArg Multiset.card hc'_eq;simp only [card_add,card_replicate] at this;omega
             have hc'_sum:c'.sum+6=d:=by
               have:=congrArg Multiset.sum hc'_eq;rw [hcsum] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
             have hodd' : ∃ u ∈ (2::ₘbr)+c',Odd u:=by
               rcases hodd with ⟨u,hu_mem,hu_odd⟩;rcases mem_add.mp hu_mem with hub | huc
               · rw [hbr_eq] at hub;rcases mem_add.mp hub with h4 | hub'
                 · have:=(mem_replicate.mp h4).2;rcases hu_odd with ⟨m,hm⟩;omega
                 · exact ⟨u,mem_add.mpr (Or.inl (mem_cons_of_mem hub')),hu_odd⟩
               · rw [hc'_eq] at huc;rcases mem_add.mp huc with h2 | huc'
                 · have:=(mem_replicate.mp h2).2;rcases hu_odd with ⟨m,hm⟩;omega
                 · exact ⟨u,mem_add.mpr (Or.inr huc'),hu_odd⟩
             have hgcd1:((2::ₘbr)+c').gcd=1:=by
               rcases hodd' with ⟨u,hu_m,hu_o⟩
               exact _ao
                 (mem_add.mpr (Or.inl (mem_cons_self 2 br))) hu_m hu_o
             have hc'_ne:c'≠ 0:=by intro h0;subst h0;simp at hc'_sum;omega
             have hc'_c1:1≤ c'.card:=card_pos.mpr hc'_ne
             have hmt:=_W ((2::ₘbr).card+c'.card) (d:=d - 6) rfl
               (by simp) hc'_ne
               (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ mem_add.mpr (Or.inr hx'))))
               (fun y hy => (hc12 y (hc'_eq ▸ mem_add.mpr (Or.inr hy))).1)
               (by rw [sum_cons];omega) (by omega)
               (by rw [hgcd1,one_mul,card_cons];clear * - hrh hbr_card hc'_card hfd hbr_sum;omega)
             rcases _bV with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
             have hr0:_aF (d - 6) (f - 6) (2::ₘbr) c' :=
               _R rfl (by rw [card_cons];clear * - hrh hbr_card hc'_card;omega)
                 (_ac hmt)
             have hgl:=_ag (d:=d - 6) (f:=f - 6)
               (by clear * - hrh hbr_card hc'_card hc'_c1;omega)
               (by clear * - hfd hrh hbr_card hc'_card hbr_sum;omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
             have hres:=_R (d':=d) (f':=f) (by omega)
               (by clear * - hrh hbr_card hc'_card hc'_c1;omega) hgl
             have hrep2_4:Multiset.replicate 2 4=(4::ₘ({4}:Multiset ℕ)):=rfl;have hrep3_2:Multiset.replicate 3 2=({2,2,2}:Multiset ℕ):=rfl
             rw [show (2+2)::ₘ(br+{4})=b by rw [hbr_eq,hrep2_4];simp only [← singleton_add];abel,
               show c'+{2,2,2}=c by rw [add_comm,← hrep3_2,← hc'_eq]] at hres
             exact hres

           · by_cases hs:f < d
             · have hs1:d - f=1:=by clear * - hbal hb3 hb4 hs;omega
               have hb4_1:b.count 4=1:=by clear * - hbal hb3 hb4 hs;omega
               have h4b:4 ∈ b:=count_pos.mp (by omega)
               have h2c:2 ∈ c:=count_pos.mp (by clear * - hk_eq hb2;omega)
               obtain ⟨br,rfl⟩:=exists_cons_of_mem h4b;obtain ⟨cr,rfl⟩:=exists_cons_of_mem h2c
               have hprev:=ih (d - 2) (by rw [sum_cons] at hbsum;omega)
                 (f:=f - 1) (b:=2::ₘbr) (c:=cr)
                 (by clear * - hrh hb2 hc2;omega) (by omega) (by simp)
                 (by rw [card_cons] at hc2;omega)
                 (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (mem_cons_of_mem hx')))
                 (fun y hy => hc12 y (mem_cons_of_mem hy))
                 (by rw [sum_cons] at hbsum ⊢;omega)
                 (by rw [sum_cons] at hcsum;omega)
                 (by simp only [card_cons] at hrh ⊢;omega)
               have hres:=_c5 (d:=d - 2) (f:=f - 1) (by clear * - hrh hb2 hc2;omega) (by omega) hprev
               exact _R (by rw [sum_cons] at hbsum;omega) (by clear * - hrh hb2 hc2;omega) hres
             · have hfd_eq:f=d:=by omega
               subst f

               by_cases h2b:2 ∈ b
               · have h2c:2 ∈ c:=count_pos.mp (by clear * - hk_eq hb2;omega)
                 obtain ⟨br,rfl⟩:=exists_cons_of_mem h2b;obtain ⟨cr,rfl⟩:=exists_cons_of_mem h2c
                 have hprev:=ih (d - 2) (by rw [sum_cons] at hbsum;omega)
                   (f:=d - 2) (b:=br) (c:=cr)
                   (by clear * - hrh hb2 hc2;omega) le_rfl
                   (by rw [card_cons] at hb2;omega) (by rw [card_cons] at hc2;omega)
                   (fun x hx => hbpos x (mem_cons_of_mem hx))
                   (fun y hy => hc12 y (mem_cons_of_mem hy))
                   (by rw [sum_cons] at hbsum;omega)
                   (by rw [sum_cons] at hcsum;omega)
                   (by rw [card_cons,card_cons] at hrh;omega)
                 have h2c':2 ∈ cr:=count_pos.mp (by
                   have:=Multiset.count_cons_self 2 cr
                   clear * - hk_eq hb2 this;omega)
                 obtain ⟨cr',rfl⟩:=exists_cons_of_mem h2c';rcases _an hprev with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
                 exact _R (by rw [sum_cons] at hbsum;omega)
                   (by rw [sum_cons] at hbsum;omega) ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩

               · by_cases h1b:1 ∈ b
                 · have h2c:2 ∈ c:=count_pos.mp (by clear * - hk_eq hb2;omega)
                   obtain ⟨br,rfl⟩:=exists_cons_of_mem h1b;obtain ⟨cr,rfl⟩:=exists_cons_of_mem h2c
                   have hprev:=ih (d - 1) (by rw [sum_cons] at hbsum;omega)
                     (f:=d - 1) (b:=br) (c:=1::ₘcr)
                     (by clear * - hrh hb2 hc2;omega) le_rfl
                     (by rw [card_cons] at hb2;omega) (by simp)
                     (fun x hx => hbpos x (mem_cons_of_mem hx))
                     (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hc12 y (mem_cons_of_mem hy')))
                     (by rw [sum_cons] at hbsum;omega)
                     (by rw [sum_cons] at hcsum ⊢;omega)
                     (by simp only [card_cons] at hrh ⊢;omega)
                   rcases _aP (d:=d - 1) (f:=d - 1) (by clear * - hrh hb2 hc2;omega) le_rfl hprev with
                     ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
                   exact _R (by rw [sum_cons] at hbsum;omega)
                     (by rw [sum_cons] at hbsum;omega) ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩

                 · by_cases h1c:1 ∈ c
                   · have hb4_1:b.count 4=1:=by
                       have h1z:b.count 1=0:=count_eq_zero.mpr h1b;have hc1_pos:1≤ c.count 1:=count_pos.mpr h1c;clear * - hbal hb3 hb4 h1z hc1_pos;omega
                     have h4b:4 ∈ b:=count_pos.mp (by omega)
                     obtain ⟨br,rfl⟩:=exists_cons_of_mem h4b;obtain ⟨cr,rfl⟩:=exists_cons_of_mem h1c
                     have hprev:=ih (d - 1) (by rw [sum_cons] at hbsum;omega)
                       (f:=d - 1) (b:=3::ₘbr) (c:=cr)
                       (by clear * - hrh hb2 hc2;omega) le_rfl
                       (by simp) (by rw [card_cons] at hc2;omega)
                       (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (mem_cons_of_mem hx')))
                       (fun y hy => hc12 y (mem_cons_of_mem hy))
                       (by rw [sum_cons] at hbsum ⊢;omega)
                       (by rw [sum_cons] at hcsum;omega)
                       (by simp only [card_cons] at hrh ⊢;omega)
                     rcases _Y (_aP (d:=d - 1) (f:=d - 1) (by clear * - hrh hb2 hc2;omega) le_rfl (_bc hprev)) with
                       ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
                     exact _R (by rw [sum_cons] at hbsum;omega)
                       (by rw [sum_cons] at hbsum;omega) ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩

                   · have h1z:b.count 1=0:=count_eq_zero.mpr h1b;have h2z:b.count 2=0:=count_eq_zero.mpr h2b;have hc1z:c.count 1=0:=count_eq_zero.mpr h1c
                     have hb3_2:b.count 3=2:=by clear * - hbal hb_cs hb2 h1z h2z hc1z hb3 hb4;omega
                     have hb4_0:b.count 4=0:=by clear * - hbal h1z hc1z hb3_2;omega
                     have hd6:d=6:=by clear * - hb_cs hbsum h1z h2z hb3_2 hb4_0;omega
                     have hb_eq:b={3,3}:=by
                       have hall : ∀ x ∈ b,x=3:=fun x hx => by
                         have h1:=hbpos x hx;have h4:=hble4 x hx;have hn1:x≠ 1:=fun h => h1b (h ▸ hx);have hn2:x≠ 2:=fun h => h2b (h ▸ hx)
                         have hn4:x≠ 4:=fun h => by
                           have:=count_pos.mpr (h ▸ hx);omega
                         omega
                       rw [_g hall,show b.card=2 by clear * - hb_cs h1z h2z hb3_2 hb4_0;omega];rfl
                     have hc_eq:c={2,2,2}:=by
                       have hall : ∀ y ∈ c,y=2:=fun y hy => by
                         have:=hc12 y hy;have hn1:y≠ 1:=fun h => h1c (h ▸ hy);omega
                       rw [_g hall,show c.card=3 by clear * - hcs hcsum hc1z hd6;omega];rfl
                     rcases _Y _c4 with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩;exact _R hd6.symm hd6.symm ⟨x,y,z,hxyz,htr,hfx,hb_eq.symm ▸ hfy,hc_eq.symm ▸ hfz⟩

     · push Not at hodd
       have hb_even : ∀ x ∈ b,Even x:=fun x hx =>
         Nat.not_odd_iff_even.mp (hodd x (mem_add.mpr (Or.inl hx)))
       have hc_eq2 : ∀ y ∈ c,y=2:=fun y hy => by
         have hev:=Nat.not_odd_iff_even.mp (hodd y (mem_add.mpr (Or.inr hy)));have:=hc12 y hy;rcases hev with ⟨m,hm⟩;omega
       have hb_ge2 : ∀ x ∈ b,2≤ x:=fun x hx => by
         have:=hbpos x hx;rcases hb_even x hx with ⟨m,hm⟩;omega
       have h4b : ∃ w ∈ b,4≤ w:=by
         by_contra hno;push Not at hno
         have h2b : ∀ x ∈ b,x=2:=fun x hx => by
           have:=hb_ge2 x hx;have:=hno x hx;rcases hb_even x hx with ⟨m,hm⟩;omega
         have hbs:b.sum=2 * b.card:=by
           rw [_g h2b];simp [mul_comm]
         have hcs2:c.sum=2 * c.card:=by
           rw [_g hc_eq2];simp [mul_comm]
         clear * - hbs hcs2 hbsum hcsum hfd hrh;omega
       rcases h4b with ⟨w,hw_mem,hw4⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem hw_mem
       have h2c:2 ∈ c:=by
         have hc_ne:c≠ 0:=card_pos.mp (by omega)
         rcases exists_mem_of_ne_zero hc_ne with ⟨y,hy⟩;exact hc_eq2 y hy ▸ hy
       obtain ⟨cr,rfl⟩:=exists_cons_of_mem h2c
       by_cases hs:f < d
       · have hprev:=ih (d - 2) (by rw [sum_cons] at hbsum;omega)
           (f:=f - 1) (b:=(w - 2)::ₘbr) (c:=cr)
           (by clear * - hrh hb2 hc2;omega) (by omega) (by simp) (by rw [card_cons] at hc2;omega)
           (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (mem_cons_of_mem hx')))
           (fun y hy => hc12 y (mem_cons_of_mem hy))
           (by rw [sum_cons] at hbsum ⊢;omega)
           (by rw [sum_cons] at hcsum;omega)
           (by simp only [card_cons] at hrh ⊢;omega)
         have hres:=_c5 (d:=d - 2) (f:=f - 1) (by clear * - hrh hb2 hc2;omega) (by omega) hprev
         have hres':_aF d f ((w - 2+2)::ₘbr) (2::ₘcr) :=
           _R (by rw [sum_cons] at hbsum;omega) (by clear * - hrh hb2 hc2;omega) hres
         rwa [show w - 2+2=w by omega] at hres'
       · have hfd_eq:f=d:=by omega
         subst f

         have h2br:2 ∈ br:=by
           by_contra hn2
           have hge4 : ∀ x ∈ br,4≤ x:=fun x hx => by
             have:=hb_ge2 x (mem_cons_of_mem hx);have hev:=hb_even x (mem_cons_of_mem hx);have hne:x≠ 2:=fun h => hn2 (h ▸ hx);rcases hev with ⟨m,hm⟩;omega
           have hbrs:=_h hge4
           have hcs2:(2::ₘcr).sum=2 * (2::ₘcr).card:=by
             rw [_g hc_eq2];simp;omega
           rw [sum_cons] at hbsum;rw [card_cons] at hrh hb2;clear * - hbrs hbsum hcs2 hcsum hrh hb2 hw4;omega
         obtain ⟨br',rfl⟩:=exists_cons_of_mem h2br
         have h2cr:2 ∈ cr:=by
           have hcr_ne:cr≠ 0:=card_pos.mp (by rw [card_cons] at hc2;omega)
           rcases exists_mem_of_ne_zero hcr_ne with ⟨y,hy⟩;exact hc_eq2 y (mem_cons_of_mem hy) ▸ hy
         obtain ⟨cr',rfl⟩:=exists_cons_of_mem h2cr
         have hprev:=ih (d - 2) (by rw [sum_cons,sum_cons] at hbsum;omega)
           (f:=d - 2) (b:=w::ₘbr') (c:=2::ₘcr')
           (by clear * - hrh hb2 hc2;omega) le_rfl (by simp) (by simp)
           (fun x hx => by
             rcases mem_cons.mp hx with rfl | hx'
             · omega
             · exact hbpos x (mem_cons_of_mem (mem_cons_of_mem hx')))
           (fun y hy => hc12 y (mem_cons_of_mem hy))
           (by simp only [sum_cons] at hbsum ⊢;omega)
           (by simp only [sum_cons] at hcsum ⊢;omega)
           (by simp only [card_cons] at hrh ⊢;omega)
         rcases _an hprev with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
         exact _R (by rw [sum_cons,sum_cons] at hbsum;omega)
           (by rw [sum_cons,sum_cons] at hbsum;omega)
           ⟨x,y,z,hxyz,htr,hfx,by rw [hfy,cons_swap],hfz⟩

private lemma _ae (h : ℕ) :
   ∀ {d f : ℕ} {b c:Multiset ℕ},
   1≤ h→ 2≤ f→ f≤ d→ b≠ 0→ c≠ 0 →
   (∀ x ∈ b,1≤ x)→ (∀ y ∈ c,1≤ y) →
   b.sum=d→ c.sum=d →
   b.card+c.card+2 * h=f+1→ _aF d f b c:=by
 induction h with
 | zero => intro _ _ _ _ hh;omega
 | succ h ih =>
   intro d f b c _ hf2 hfd hb0 hc0 hbpos hcpos hbsum hcsum hrh
   by_cases hstar:b.card=1∨c.card=1
   · rcases hstar with hb1 | hc1
     · rcases card_eq_one.mp hb1 with ⟨w,rfl⟩
       have hwd:w=d:=by simpa using hbsum
       subst hwd
       exact _ba (h+1) (by omega) hfd hc0 hcpos hcsum (by simpa using hrh)
     · rcases card_eq_one.mp hc1 with ⟨v,rfl⟩
       have hvd:v=d:=by simpa using hcsum
       subst hvd
       exact _bc (_ba (h+1) (by omega) hfd hb0 hbpos hbsum (by simpa [add_comm] using hrh))
   · have hb2:2≤ b.card:=by have:=card_pos.mpr hb0;omega
     have hc2:2≤ c.card:=by have:=card_pos.mpr hc0;omega
     by_cases hh0:h=0
     · subst hh0
       by_cases hge3:(∃ w ∈ b,3≤ w)∧(∃ v ∈ c,3≤ v)
       ·
         by_cases heven:2 ∣ (b+c).gcd
         · rcases hge3 with ⟨⟨w,hw_m,hw3⟩,⟨v,hv_m,hv3⟩⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem hw_m;obtain ⟨cr,rfl⟩:=exists_cons_of_mem hv_m
           have h2dvd : ∀ x ∈ (w::ₘbr)+(v::ₘcr),2 ∣ x:=fun x hx =>
             heven.trans (gcd_dvd hx)
           have hw4:4≤ w:=by
             rcases h2dvd w (mem_add.mpr (Or.inl (mem_cons_self _ _))) with ⟨m,hm⟩;omega
           have hv4:4≤ v:=by
             rcases h2dvd v (mem_add.mpr (Or.inr (mem_cons_self _ _))) with ⟨m,hm⟩;omega
           have hs1:f < d:=by
             have hge2 : ∀ x ∈ br+cr,2≤ x:=fun x hx => by
               have hx':x ∈ (w::ₘbr)+(v::ₘcr):=by
                 rcases mem_add.mp hx with h | h
                 · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                 · exact mem_add.mpr (Or.inr (mem_cons_of_mem h))
               rcases h2dvd x hx' with ⟨m,hm⟩
               have hpos:1≤ x:=by
                 rcases mem_add.mp hx' with h | h
                 · exact hbpos x h
                 · exact hcpos x h
               omega
             have htot:=_h hge2;rw [sum_add,card_add] at htot;rw [sum_cons] at hbsum hcsum;rw [card_cons,card_cons] at hrh;omega
           set B0:=(w - 3)::ₘbr;set C0:=(v - 3)::ₘcr;set g0:=(B0+C0).gcd
           have hg0_odd:Odd g0:=by
             have hdvd:g0 ∣ w - 3:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
             have hw_odd:Odd (w - 3):=by
               rcases h2dvd w (mem_add.mpr (Or.inl (mem_cons_self _ _))) with ⟨m,hm⟩
               exact ⟨m - 2,by omega⟩
             exact Odd.of_dvd_nat hw_odd hdvd
           have hg0_le:g0 * (B0.card+C0.card - 1)≤ d - 3:=by
             have hcop2:Nat.Coprime 2 g0:=by
               rcases hg0_odd with ⟨m,hm⟩;rw [hm,Nat.coprime_two_left];exact ⟨m,rfl⟩
             have hrest_ge : ∀ x ∈ br+cr,2 * g0≤ x:=fun x hx => by
               have h2x:2 ∣ x:=h2dvd x (by
                 rcases mem_add.mp hx with h | h
                 · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                 · exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
               have hgx:g0 ∣ x:=gcd_dvd (by
                 rcases mem_add.mp hx with h | h
                 · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                 · exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
               have hxpos:0 < x:=by
                 rcases mem_add.mp hx with h | h
                 · exact hbpos x (mem_cons_of_mem h)
                 · exact hcpos x (mem_cons_of_mem h)
               exact _a7 hxpos (hcop2.mul_dvd_of_dvd_of_dvd h2x hgx)
             have hsum_rc:=_h hrest_ge
             have hw_ge:g0≤ w - 3:=_a7 (by omega)
               (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
             have hv_ge:g0≤ v - 3:=_a7 (by omega)
               (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _))))
             have hw_ge':g0+3≤ w:=by omega
             have hv_ge':g0+3≤ v:=by omega
             rw [sum_add] at hsum_rc;rw [sum_cons] at hbsum hcsum;simp only [B0,C0,card_cons,card_add] at hsum_rc ⊢
             have hle2:2 * (g0 * (br.card+cr.card+1)+3)≤ 2 * d:=by
               nlinarith only [hsum_rc,hw_ge',hv_ge',hbsum,hcsum]
             rw [show br.card+1+(cr.card+1) - 1=br.card+cr.card+1 by omega]
             omega
           have hmt:=_W (B0.card+C0.card) (d:=d - 3) rfl
             (by simp [B0]) (by simp [C0])
             (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (mem_cons_of_mem hx')))
             (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (mem_cons_of_mem hy')))
             (by simp [B0];rw [sum_cons] at hbsum;omega)
             (by simp [C0];rw [sum_cons] at hcsum;omega) hg0_le
           have hr0:_aF (d - 3) (f - 2) B0 C0 :=
             _R rfl (by simp only [B0,C0,card_cons] at *;omega) (_ac hmt)
           have h1:=_a8 (d:=d - 3) (f:=f - 2) (by omega) (by omega) hr0
           have h2:=_aB 1 (d:=d - 3+2) (f:=f - 2+2) (by omega) h1
           rcases h2 with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
           exact _R (by omega) (by omega)
             ⟨x,y,z,hxyz,htr,hfx,by rwa [show w - 3+2+1=w by omega] at hfy,
               by rwa [show v - 3+2+1=v by omega] at hfz⟩
         ·
           have hodd_ex:(∃ u ∈ b,Odd u)∨(∃ u ∈ c,Odd u):=by
             by_contra hno;push Not at hno
             apply heven;rw [Multiset.dvd_gcd];intro x hx;rcases mem_add.mp hx with h | h
             · rcases Nat.not_odd_iff_even.mp (hno.1 x h) with ⟨m,rfl⟩;exact ⟨m,by omega⟩
             · rcases Nat.not_odd_iff_even.mp (hno.2 x h) with ⟨m,rfl⟩;exact ⟨m,by omega⟩
           have hside : ∀ (X Y:Multiset ℕ),2≤ X.card→ 2≤ Y.card →
               (∀ x ∈ X,1≤ x)→ (∀ y ∈ Y,1≤ y)→ X.sum=d→ Y.sum=d →
               X.card+Y.card+2=f+1 →
               (∃ w ∈ X,3≤ w)→ (∃ v ∈ Y,3≤ v)→ (∃ u ∈ X,Odd u) →
               _aF d f X Y:=by
             intro X Y hX2 hY2 hXp hYp hXs hYs hrhXY ⟨wX,hwX_m,hwX3⟩ ⟨vY,hvY_m,hvY3⟩ ⟨u,hu_m,hu_odd⟩;obtain ⟨Yr,rfl⟩:=exists_cons_of_mem hvY_m;set Y0:=(vY - 2)::ₘYr
             have hlift_from : ∀ (w0 : ℕ) (Xr:Multiset ℕ),X=w0::ₘXr→ 3≤ w0 →
                 (((w0 - 2)::ₘXr)+Y0).gcd * (X.card+(vY::ₘYr).card - 1)≤ d - 2 →
                 _aF d f X (vY::ₘYr):=by
               intro w0 Xr hXeq hw03 hgd
               have hmt:=_W (((w0 - 2)::ₘXr).card+Y0.card) (d:=d - 2) rfl
                 (by simp) (by simp [Y0])
                 (fun x hx => by
                   rcases mem_cons.mp hx with rfl | hx';· omega
                   · exact hXp x (hXeq ▸ mem_cons_of_mem hx'))
                 (fun y hy => by
                   rcases mem_cons.mp hy with rfl | hy';· omega
                   · exact hYp y (mem_cons_of_mem hy'))
                 (by rw [hXeq,sum_cons] at hXs;simp;omega)
                 (by rw [sum_cons] at hYs;simp [Y0];omega)
                 (by simpa [hXeq,Y0] using hgd)
               have hr0:_aF (d - 2) (f - 2) ((w0 - 2)::ₘXr) Y0 :=
                 _R rfl (by simp only [Y0,card_cons] at *;rw [hXeq,card_cons] at hrhXY;omega)
                   (_ac hmt)
               rcases _a8 (d:=d - 2) (f:=f - 2) (by omega) (by omega) hr0 with
                 ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
               have hd2:d - 2+2=d:=by rw [sum_cons] at hYs;omega
               have hf2':f - 2+2=f:=by omega
               rw [show w0 - 2+2=w0 by omega,← hXeq] at hfy
               rw [show vY - 2+2=vY by omega] at hfz
               exact _R hd2 hf2' ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩
             by_cases h1X:1 ∈ X
             · obtain ⟨Xr,hXeq⟩:=exists_cons_of_mem hwX_m
               have h1Xr:1 ∈ Xr:=by
                 rw [hXeq] at h1X
                 exact (mem_cons.mp h1X).elim (fun h => by omega) (fun h => h)
               have hg1:(((wX - 2)::ₘXr)+Y0).gcd=1 :=
                 _V (mem_add.mpr (Or.inl (mem_cons_of_mem h1Xr)))
               exact hlift_from wX Xr hXeq hwX3 (by rw [hg1,one_mul];omega)
             · by_cases h2X:2 ∈ X
               · obtain ⟨Xr,hXeq⟩:=exists_cons_of_mem hwX_m
                 have h2Xr:2 ∈ Xr:=by
                   rw [hXeq] at h2X
                   exact (mem_cons.mp h2X).elim (fun h => by omega) (fun h => h)
                 have hodd_X0 : ∃ z ∈ (wX - 2)::ₘXr,Odd z:=by
                   rw [hXeq] at hu_m;rcases mem_cons.mp hu_m with huw | hu'
                   · rw [huw] at hu_odd
                     exact ⟨wX - 2,mem_cons_self _ _,by rcases hu_odd with ⟨m,hm⟩;exact ⟨m - 1,by omega⟩⟩
                   · exact ⟨u,mem_cons_of_mem hu',hu_odd⟩
                 rcases hodd_X0 with ⟨z0,hz0_m,hz0_o⟩
                 have hg1:(((wX - 2)::ₘXr)+Y0).gcd=1 :=
                   _ao
                     (mem_add.mpr (Or.inl (mem_cons_of_mem h2Xr)))
                     (mem_add.mpr (Or.inl hz0_m)) hz0_o
                 exact hlift_from wX Xr hXeq hwX3 (by rw [hg1,one_mul];omega)
               · have hX3 : ∀ x ∈ X,3≤ x:=fun x hx => by
                   have:=hXp x hx;have hn1:x≠ 1:=fun h => h1X (h ▸ hx);have hn2:x≠ 2:=fun h => h2X (h ▸ hx);omega
                 obtain ⟨Xr,hXeq⟩:=exists_cons_of_mem hu_m;have hu3:3≤ u:=hX3 u hu_m
                 by_cases hu_eq3:u=3
                 · have hg1:(((u - 2)::ₘXr)+Y0).gcd=1 :=
                     _V (by rw [hu_eq3];exact mem_add.mpr (Or.inl (mem_cons_self 1 Xr)))
                   exact hlift_from u Xr hXeq hu3 (by rw [hg1,one_mul];omega)
                 · have hXr_ne:Xr≠ 0:=card_pos.mp (by rw [hXeq,card_cons] at hX2;omega)
                   rcases exists_mem_of_ne_zero hXr_ne with ⟨w2,hw2_m⟩;have hw2_3:3≤ w2:=hX3 w2 (hXeq ▸ mem_cons_of_mem hw2_m);obtain ⟨R,rfl⟩:=exists_cons_of_mem hw2_m;set g1:=(((u - 2)::ₘw2::ₘR)+Y0).gcd;set g2:=(((w2 - 2)::ₘu::ₘR)+Y0).gcd
                   have hcop:Nat.Coprime g1 g2:=by
                     rw [Nat.coprime_iff_gcd_eq_one];set k:=Nat.gcd g1 g2;have hk1:k ∣ g1:=Nat.gcd_dvd_left g1 g2;have hk2:k ∣ g2:=Nat.gcd_dvd_right g1 g2;have hku1:k ∣ u - 2:=hk1.trans (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))));have hku2:k ∣ u:=hk2.trans (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
                     have hk2_dvd:k ∣ 2:=by rw [show 2=u - (u - 2) by omega];exact Nat.dvd_sub hku2 hku1
                     have hk_odd:Odd k:=Odd.of_dvd_nat hu_odd hku2
                     have hk_le:k≤ 2:=Nat.le_of_dvd (by decide) hk2_dvd
                     rcases hk_odd with ⟨m,hm⟩;omega
                   by_cases hg1_1:g1=1
                   · exact hlift_from u (w2::ₘR) hXeq hu3 (by change g1 * _≤ _;rw [hg1_1,one_mul];omega)
                   · by_cases hg2_1:g2=1
                     · exact hlift_from w2 (u::ₘR) (by rw [hXeq,cons_swap]) hw2_3
                         (by change g2 * _≤ _;rw [hg2_1,one_mul];omega)
                     · have hg1_odd:Odd g1:=Odd.of_dvd_nat (by rcases hu_odd with ⟨m,hm⟩;exact ⟨m - 1,by omega⟩)
                         (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
                       have hg2_odd:Odd g2:=Odd.of_dvd_nat hu_odd
                         (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
                       have hg1_3:3≤ g1:=by rcases hg1_odd with ⟨m,hm⟩;omega
                       have hg2_3:3≤ g2:=by rcases hg2_odd with ⟨m,hm⟩;omega
                       have hRY_ge : ∀ x ∈ R+Y0,g1 * g2≤ x:=fun x hx => by
                         have h1:g1 ∣ x:=gcd_dvd (by
                           rcases mem_add.mp hx with h | h
                           · exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem h)))
                           · exact mem_add.mpr (Or.inr h))
                         have h2:g2 ∣ x:=gcd_dvd (by
                           rcases mem_add.mp hx with h | h
                           · exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem h)))
                           · exact mem_add.mpr (Or.inr h))
                         have hpos:0 < x:=by
                           rcases mem_add.mp hx with h | h
                           · exact hXp x (hXeq ▸ mem_cons_of_mem (mem_cons_of_mem h))
                           · rcases mem_cons.mp h with rfl | hy';· omega
                             · exact hYp x (mem_cons_of_mem hy')
                         exact _a7 hpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
                       have hsum_RY:=_h hRY_ge
                       have hu1_ge:g1≤ u - 2:=_a7 (by omega)
                         (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
                       have hw2_ge:g1≤ w2:=_a7 (by omega)
                         (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
                       rw [sum_add,card_add] at hsum_RY;rw [hXeq,sum_cons,sum_cons] at hXs;rw [sum_cons] at hYs
                       have hY0s:Y0.sum+2=d:=by simp [Y0];omega
                       have hY0c:Y0.card=(vY::ₘYr).card:=by simp [Y0]
                       have hu1_ge':g1+2≤ u:=by omega
                       rw [hXeq,card_cons,card_cons] at hX2
                       have h3g:3 * g1≤ g1 * g2:=by
                         rw [mul_comm 3 g1];exact Nat.mul_le_mul_left g1 hg2_3
                       have hsum3:(R.card+Y0.card) * (3 * g1)≤ R.sum+Y0.sum :=
                         le_trans (Nat.mul_le_mul_left _ h3g) hsum_RY
                       have hle2:2 * (g1 * (R.card+Y0.card+1)+2)≤ 2 * d:=by
                         nlinarith only [hsum3,hu1_ge',hw2_ge,hXs,hY0s]
                       have hgd1:g1 * (R.card+1+1+(vY::ₘYr).card - 1)≤ d - 2:=by
                         rw [← hY0c,show R.card+1+1+Y0.card - 1=R.card+Y0.card+1 by omega]
                         omega
                       exact hlift_from u (w2::ₘR) hXeq hu3 (by
                         change g1 * (X.card+(vY::ₘYr).card - 1)≤ d - 2
                         rw [hXeq,card_cons,card_cons];exact hgd1)
           rcases hodd_ex with hodd_b | hodd_c
           · exact hside b c hb2 hc2 hbpos hcpos hbsum hcsum hrh hge3.1 hge3.2 hodd_b
           · exact _bc (hside c b hc2 hb2 hcpos hbpos hcsum hbsum (by omega) hge3.2 hge3.1 hodd_c)
       ·
         by_cases hc_le2 : ∀ y ∈ c,y≤ 2
         · exact _cb d hf2 hfd (by omega) (by omega) hbpos
             (fun y hy => ⟨hcpos y hy,hc_le2 y hy⟩) hbsum hcsum hrh
         · have hb_le2 : ∀ x ∈ b,x≤ 2:=by
             intro x hx;by_contra hgt;apply hc_le2;intro y hy;by_contra hgt2
             exact hge3 ⟨⟨x,hx,by omega⟩,⟨y,hy,by omega⟩⟩
           exact _bc (_cb d hf2 hfd (by omega) (by omega) hcpos
             (fun x hx => ⟨hbpos x hx,hb_le2 x hx⟩) hcsum hbsum (by omega))
     ·
       have hh1:1≤ h:=by omega
       by_cases hge3:(∃ w ∈ b,3≤ w)∧(∃ v ∈ c,3≤ v)
       · rcases hge3 with ⟨⟨w,hw_m,hw3⟩,⟨v,hv_m,hv3⟩⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem hw_m;obtain ⟨cr,rfl⟩:=exists_cons_of_mem hv_m
         have hprev:=ih (d:=d - 2) (f:=f - 2) (b:=(w - 2)::ₘbr) (c:=(v - 2)::ₘcr)
           hh1 (by rw [card_cons,card_cons] at hrh;omega)
           (by omega) (by simp) (by simp)
           (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (mem_cons_of_mem hx')))
           (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (mem_cons_of_mem hy')))
           (by rw [sum_cons] at hbsum ⊢;omega)
           (by rw [sum_cons] at hcsum ⊢;omega)
           (by rw [card_cons,card_cons] at hrh ⊢;omega)
         rcases _a8 (d:=d - 2) (f:=f - 2) (by rw [card_cons,card_cons] at hrh;omega) (by omega) hprev with
           ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩
         have hd2:d - 2+2=d:=by rw [sum_cons] at hbsum;omega
         have hf2':f - 2+2=f:=by rw [card_cons,card_cons] at hrh;omega
         rw [show w - 2+2=w by omega] at hfy
         rw [show v - 2+2=v by omega] at hfz
         exact _R hd2 hf2' ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩
       ·
         have hdrop : ∀ (X Y:Multiset ℕ),2≤ X.card→ 2≤ Y.card →
             (∀ x ∈ X,1≤ x)→ (∀ y ∈ Y,1≤ y∧y≤ 2)→ X.sum=d→ Y.sum=d →
             X.card+Y.card+2 * (h+1)=f+1→ _aF d f X Y:=by
           intro X Y hX2 hY2 hXp hY12 hXs hYs hrhXY;have hYcs:=_b2 (fun y hy => (hY12 y hy).1) (fun y hy => (hY12 y hy).2)
           have hk_eq:Y.count 2=X.card+(d - f)+2 * h+1:=by
             clear * - hYcs hYs hfd hrhXY;omega
           by_cases h5 : ∃ w ∈ X,5≤ w
           · rcases h5 with ⟨w,hw_m,hw5⟩;obtain ⟨Xr,rfl⟩:=exists_cons_of_mem hw_m
             have hk2:2≤ Y.count 2:=by clear * - hk_eq hX2 hh1;omega
             rcases _j (m:=Y) (v:=2) (k:=2) hk2 with ⟨Y',hY'_eq⟩
             have hY'_card:Y'.card+2=Y.card:=by
               have:=congrArg Multiset.card hY'_eq;simp only [card_add,card_replicate] at this;omega
             have hY'_sum:Y'.sum+4=d:=by
               have:=congrArg Multiset.sum hY'_eq;rw [hYs] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
             have hprev:=ih (d:=d - 4) (f:=f - 4) (b:=(w - 4)::ₘXr) (c:=Y')
               hh1 (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1;omega)
               (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1;omega)
               (by simp) (card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1;omega))
               (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (mem_cons_of_mem hx')))
               (fun y hy => (hY12 y (hY'_eq ▸ mem_add.mpr (Or.inr hy))).1)
               (by rw [sum_cons] at hXs ⊢;omega) (by omega)
               (by rw [card_cons] at hrhXY ⊢;clear * - hrhXY hY'_card;omega)
             rcases _b9 with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
             have hgl:=_ag (d:=d - 4) (f:=f - 4)
               (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1;omega)
               (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1;omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
             have hres:=_R (d':=d) (f':=f) (by omega) (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1;omega) hgl
             have hrep2:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl
             rw [show w - 4+4=w by omega,add_zero,add_comm Y',← hrep2,← hY'_eq] at hres
             exact hres
           · push Not at h5
             have hXle4 : ∀ x ∈ X,x≤ 4:=fun x hx => by have:=h5 x hx;omega
             have hXcs:=_b8 hXp hXle4
             have hbal:2 * X.count 4+X.count 3=X.count 1+2 * (d - f)+4 * h+2+Y.count 1:=by
               clear * - hXcs hXs hYcs hYs hk_eq;omega
             by_cases hX3:3≤ X.count 3
             · rcases _j (m:=X) (v:=3) (k:=3) hX3 with ⟨Xr,hXr_eq⟩
               have hk4:4≤ Y.count 2:=by clear * - hk_eq hX2 hh1;omega
               rcases _j (m:=Y) (v:=2) (k:=4) hk4 with ⟨Y',hY'_eq⟩
               have hXr_card:Xr.card+3=X.card:=by
                 have:=congrArg Multiset.card hXr_eq;simp only [card_add,card_replicate] at this;omega
               have hXr_sum:Xr.sum+9=d:=by
                 have:=congrArg Multiset.sum hXr_eq;rw [hXs] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
               have hY'_card:Y'.card+4=Y.card:=by
                 have:=congrArg Multiset.card hY'_eq;simp only [card_add,card_replicate] at this;omega
               have hY'_sum:Y'.sum+8=d:=by
                 have:=congrArg Multiset.sum hY'_eq;rw [hYs] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
               have hprev:=ih (d:=d - 8) (f:=f - 8) (b:=1::ₘXr) (c:=Y')
                 hh1 (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1;omega)
                 (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1;omega)
                 (by simp) (card_pos.mp (by clear * - hY'_card hk_eq hYcs hXcs hX3 hh1;omega))
                 (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ mem_add.mpr (Or.inr hx'))))
                 (fun y hy => (hY12 y (hY'_eq ▸ mem_add.mpr (Or.inr hy))).1)
                 (by rw [sum_cons];omega) (by omega)
                 (by rw [card_cons];clear * - hrhXY hXr_card hY'_card;omega)
               rcases _bW with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
               have hgl:=_ag (d:=d - 8) (f:=f - 8)
                 (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1;omega)
                 (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1;omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
               have hres:=_R (d':=d) (f':=f) (by omega) (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1;omega) hgl
               have hrep3:Multiset.replicate 3 3=(3::ₘ({3,3}:Multiset ℕ)):=rfl;have hrep4:Multiset.replicate 4 2=({2,2,2,2}:Multiset ℕ):=rfl
               rw [show (1+2)::ₘ(Xr+{3,3})=X by rw [hXr_eq,hrep3];simp only [← singleton_add];abel,
                 show Y'+{2,2,2,2}=Y by rw [add_comm,← hrep4,← hY'_eq]] at hres
               exact hres
             · have hX4:2≤ X.count 4:=by clear * - hbal hX3 hh1;omega
               rcases _j (m:=X) (v:=4) (k:=2) hX4 with ⟨Xr,hXr_eq⟩
               have hk3:3≤ Y.count 2:=by clear * - hk_eq hX2 hh1;omega
               rcases _j (m:=Y) (v:=2) (k:=3) hk3 with ⟨Y',hY'_eq⟩
               have hXr_card:Xr.card+2=X.card:=by
                 have:=congrArg Multiset.card hXr_eq;simp only [card_add,card_replicate] at this;omega
               have hXr_sum:Xr.sum+8=d:=by
                 have:=congrArg Multiset.sum hXr_eq;rw [hXs] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
               have hY'_card:Y'.card+3=Y.card:=by
                 have:=congrArg Multiset.card hY'_eq;simp only [card_add,card_replicate] at this;omega
               have hY'_sum:Y'.sum+6=d:=by
                 have:=congrArg Multiset.sum hY'_eq;rw [hYs] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
               have hprev:=ih (d:=d - 6) (f:=f - 6) (b:=2::ₘXr) (c:=Y')
                 hh1 (by clear * - hrhXY hX2 hYcs hk_eq hh1;omega)
                 (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1;omega)
                 (by simp) (card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1;omega))
                 (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ mem_add.mpr (Or.inr hx'))))
                 (fun y hy => (hY12 y (hY'_eq ▸ mem_add.mpr (Or.inr hy))).1)
                 (by rw [sum_cons];omega) (by omega)
                 (by rw [card_cons];clear * - hrhXY hXr_card hY'_card;omega)
               rcases _bV with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
               have hgl:=_ag (d:=d - 6) (f:=f - 6)
                 (by clear * - hrhXY hX2 hYcs hk_eq hh1;omega)
                 (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1;omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
               have hres:=_R (d':=d) (f':=f) (by omega) (by clear * - hrhXY hX2 hYcs hk_eq hh1;omega) hgl
               have hrep2_4:Multiset.replicate 2 4=(4::ₘ({4}:Multiset ℕ)):=rfl;have hrep3_2:Multiset.replicate 3 2=({2,2,2}:Multiset ℕ):=rfl
               rw [show (2+2)::ₘ(Xr+{4})=X by rw [hXr_eq,hrep2_4];simp only [← singleton_add];abel,
                 show Y'+{2,2,2}=Y by rw [add_comm,← hrep3_2,← hY'_eq]] at hres
               exact hres
         by_cases hc_le2 : ∀ y ∈ c,y≤ 2
         · exact hdrop b c hb2 hc2 hbpos (fun y hy => ⟨hcpos y hy,hc_le2 y hy⟩) hbsum hcsum hrh
         · have hb_le2 : ∀ x ∈ b,x≤ 2:=by
             intro x hx;by_contra hgt;apply hc_le2;intro y hy;by_contra hgt2
             exact hge3 ⟨⟨x,hx,by omega⟩,⟨y,hy,by omega⟩⟩
           exact _bc (hdrop c b hc2 hb2 hcpos (fun x hx => ⟨hbpos x hx,hb_le2 x hx⟩) hcsum hbsum (by omega))

private lemma _b1 {d h w0 v0 : ℕ} {X Y:Multiset ℕ}
   (hh2:2≤ h) (hw2:2≤ w0) (hwv:w0+v0=5)
   (hX3 : ∀ x ∈ X,3≤ x) (hY2 : ∀ y ∈ Y,y=2)
   (hXs:w0+X.sum=d) (hYs:v0+Y.sum=d)
   (hrhXY:X.card+Y.card+2 * h+1=d)
   (ihXY : ∀ {d' h' : ℕ} {X' Y':Multiset ℕ},d' < d→ 1≤ h' →
     (∀ x ∈ X',1≤ x)→ (∀ y ∈ Y',1≤ y) →
     w0+X'.sum=d'→ v0+Y'.sum=d' →
     (w0::ₘX').card+(v0::ₘY').card+2 * h'=d'+1 →
     _G d' d' (w0::ₘX') (v0::ₘY') w0 v0) :
   _G d d (w0::ₘX) (v0::ₘY) w0 v0:=by
 have hYs_eq:Y.sum=2 * Y.card:=by
   rw [_g hY2];simp [mul_comm]
 have hYc_eq:Y.card=X.card+2 * h+1 - v0:=by clear * - hYs hYs_eq hrhXY;omega
 have hYcnt2:Y.count 2=Y.card:=by
   conv_lhs => rw [_g hY2]
   exact count_replicate_self 2 Y.card
 by_cases h5 : ∃ w' ∈ X,5≤ w'
 · rcases h5 with ⟨w',hw'_m,hw'5⟩;obtain ⟨Xr,rfl⟩:=exists_cons_of_mem hw'_m
   have hk2:2≤ Y.count 2:=by
     rw [card_cons] at hYc_eq;clear * - hYc_eq hYcnt2 hh2 hw2 hwv;omega
   rcases _j (m:=Y) (v:=2) (k:=2) hk2 with ⟨Y',hY'_eq⟩
   have hY'_card:Y'.card+2=Y.card:=by
     have:=congrArg Multiset.card hY'_eq;simp only [card_add,card_replicate] at this;omega
   have hY'_sum:Y'.sum+4=Y.sum:=by
     have:=congrArg Multiset.sum hY'_eq;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
   have hprev:=ihXY (d':=d - 4) (h':=h - 1) (X':=(w' - 4)::ₘXr) (Y':=Y')
     (by rw [sum_cons] at hXs;clear * - hXs hw'5;omega) (by clear * - hh2;omega)
     (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have:=hX3 x (mem_cons_of_mem hx');omega))
     (fun y hy => by have:=hY2 y (hY'_eq ▸ mem_add.mpr (Or.inr hy));omega)
     (by rw [sum_cons] at hXs ⊢;clear * - hXs hw'5;omega) (by clear * - hYs hY'_sum;omega)
     (by simp only [card_cons] at hrhXY ⊢;clear * - hrhXY hY'_card hh2;omega)
   rcases _b9 with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
   have hgl:=_ay (d:=d - 4) (f:=d - 4)
     (by rw [sum_cons] at hXs;clear * - hXs hw'5 hw2;omega) le_rfl
     hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
   have hres:=_z (d':=d) (f':=d)
     (by rw [sum_cons] at hXs;clear * - hXs hw'5;omega)
     (by rw [sum_cons] at hXs;clear * - hXs hw'5;omega) hgl
   have hrep2:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl
   rw [show w' - 4+4=w' by omega,add_zero,
     show (v0::ₘY')+{2,2}=v0::ₘY by rw [cons_add,add_comm Y',← hrep2,← hY'_eq]] at hres
   exact hres
 · push Not at h5
   have hXle4 : ∀ x ∈ X,x≤ 4:=fun x hx => by have:=h5 x hx;omega
   have hXcs:=_bq (fun x hx => by have:=hX3 x hx;omega) hXle4
   have hX2z:X.count 2=0:=count_eq_zero.mpr (fun hm => by have:=hX3 2 hm;omega)
   have hbal:2 * X.count 4+X.count 3=4 * h - 3:=by
     clear * - hXcs hX2z hXs hYs hYs_eq hrhXY hwv hh2;omega
   by_cases hX3_ge:3≤ X.count 3
   · rcases _j (m:=X) (v:=3) (k:=3) hX3_ge with ⟨Xr,hXr_eq⟩
     have hXc3:3≤ X.card:=by clear * - hXcs hX3_ge;omega
     have hk4:4≤ Y.count 2:=by clear * - hYc_eq hYcnt2 hXc3 hh2 hw2 hwv;omega
     rcases _j (m:=Y) (v:=2) (k:=4) hk4 with ⟨Y',hY'_eq⟩
     have hXr_card:Xr.card+3=X.card:=by
       have:=congrArg Multiset.card hXr_eq;simp only [card_add,card_replicate] at this;omega
     have hXr_sum:Xr.sum+9=X.sum:=by
       have:=congrArg Multiset.sum hXr_eq;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     have hY'_card:Y'.card+4=Y.card:=by
       have:=congrArg Multiset.card hY'_eq;simp only [card_add,card_replicate] at this;omega
     have hY'_sum:Y'.sum+8=Y.sum:=by
       have:=congrArg Multiset.sum hY'_eq;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     have hprev:=ihXY (d':=d - 8) (h':=h - 1) (X':=1::ₘXr) (Y':=Y')
       (by clear * - hXs hXr_sum;omega) (by clear * - hh2;omega)
       (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have:=hX3 x (hXr_eq ▸ mem_add.mpr (Or.inr hx'));omega))
       (fun y hy => by have:=hY2 y (hY'_eq ▸ mem_add.mpr (Or.inr hy));omega)
       (by rw [sum_cons];clear * - hXs hXr_sum;omega) (by clear * - hYs hY'_sum;omega)
       (by simp only [card_cons];clear * - hrhXY hXr_card hY'_card hh2;omega)
     rcases _bW with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
     have hgl:=_ay (d:=d - 8) (f:=d - 8)
       (by clear * - hXs hXr_sum;omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
     have hres:=_z (d':=d) (f':=d)
       (by clear * - hXs hXr_sum;omega) (by clear * - hXs hXr_sum;omega) hgl
     have hrep3:Multiset.replicate 3 3=(3::ₘ({3,3}:Multiset ℕ)):=rfl;have hrep4:Multiset.replicate 4 2=({2,2,2,2}:Multiset ℕ):=rfl
     rw [show (1+2)::ₘ(Xr+{3,3})=X by rw [hXr_eq,hrep3];simp only [← singleton_add];abel,
       show (v0::ₘY')+{2,2,2,2}=v0::ₘY by rw [cons_add,add_comm Y',← hrep4,← hY'_eq]] at hres
     exact hres
   · have hX4_ge:2≤ X.count 4:=by clear * - hbal hX3_ge hh2;omega
     rcases _j (m:=X) (v:=4) (k:=2) hX4_ge with ⟨Xr,hXr_eq⟩
     have hXc2:2≤ X.card:=by clear * - hXcs hX4_ge;omega
     have hk3:3≤ Y.count 2:=by clear * - hYc_eq hYcnt2 hXc2 hh2 hw2 hwv;omega
     rcases _j (m:=Y) (v:=2) (k:=3) hk3 with ⟨Y',hY'_eq⟩
     have hXr_card:Xr.card+2=X.card:=by
       have:=congrArg Multiset.card hXr_eq;simp only [card_add,card_replicate] at this;omega
     have hXr_sum:Xr.sum+8=X.sum:=by
       have:=congrArg Multiset.sum hXr_eq;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     have hY'_card:Y'.card+3=Y.card:=by
       have:=congrArg Multiset.card hY'_eq;simp only [card_add,card_replicate] at this;omega
     have hY'_sum:Y'.sum+6=Y.sum:=by
       have:=congrArg Multiset.sum hY'_eq;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     have hprev:=ihXY (d':=d - 6) (h':=h - 1) (X':=2::ₘXr) (Y':=Y')
       (by clear * - hXs hXr_sum;omega) (by clear * - hh2;omega)
       (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have:=hX3 x (hXr_eq ▸ mem_add.mpr (Or.inr hx'));omega))
       (fun y hy => by have:=hY2 y (hY'_eq ▸ mem_add.mpr (Or.inr hy));omega)
       (by rw [sum_cons];clear * - hXs hXr_sum;omega) (by clear * - hYs hY'_sum;omega)
       (by simp only [card_cons];clear * - hrhXY hXr_card hY'_card hh2;omega)
     rcases _bV with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hou₂⟩
     have hgl:=_ay (d:=d - 6) (f:=d - 6)
       (by clear * - hXs hXr_sum;omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
     have hres:=_z (d':=d) (f':=d)
       (by clear * - hXs hXr_sum;omega) (by clear * - hXs hXr_sum;omega) hgl
     have hrep2_4:Multiset.replicate 2 4=(4::ₘ({4}:Multiset ℕ)):=rfl;have hrep3_2:Multiset.replicate 3 2=({2,2,2}:Multiset ℕ):=rfl
     rw [show (2+2)::ₘ(Xr+{4})=X by rw [hXr_eq,hrep2_4];simp only [← singleton_add];abel,
       show (v0::ₘY')+{2,2,2}=v0::ₘY by rw [cons_add,add_comm Y',← hrep3_2,← hY'_eq]] at hres
     exact hres

private lemma _cp :
   ∀ (d : ℕ) {h : ℕ} {br cr:Multiset ℕ},
   1≤ h→ (∀ x ∈ br,1≤ x)→ (∀ y ∈ cr,1≤ y) →
   2+br.sum=d→ 3+cr.sum=d →
   (2::ₘbr).card+(3::ₘcr).card+2 * h=d+1 →
   _G d d (2::ₘbr) (3::ₘcr) 2 3:=by
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih =>
   intro h br cr hh hbrp hcrp hbs hcs hrh
   have hrh':br.card+cr.card+2 * h+1=d:=by
     rw [card_cons,card_cons] at hrh;omega
   by_cases hstar:br=0∨cr=0
   · rcases hstar with rfl | rfl
     · simp only [Multiset.sum_zero,add_zero] at hbs;simp only [Multiset.card_zero] at hrh';omega
     · simp only [Multiset.sum_zero,add_zero] at hcs
       have hbr_ne:br≠ 0:=by intro h0;subst h0;simp at hbs;omega
       have hbr1:1≤ br.card:=card_pos.mpr hbr_ne;simp only [Multiset.card_zero] at hrh';omega
   · have hbr1:1≤ br.card:=card_pos.mpr (fun h0 => hstar (Or.inl h0));have hcr1:1≤ cr.card:=card_pos.mpr (fun h0 => hstar (Or.inr h0))

     by_cases h33:(∃ w' ∈ br,3≤ w')∧(∃ v' ∈ cr,3≤ v')
     · rcases h33 with ⟨⟨w',hw'_m,hw'3⟩,⟨v',hv'_m,hv'3⟩⟩;obtain ⟨br',rfl⟩:=exists_cons_of_mem hw'_m;obtain ⟨cr',rfl⟩:=exists_cons_of_mem hv'_m
       have hprev:_G (d - 2) (d - 2) (2::ₘ(w' - 2)::ₘbr') (3::ₘ(v' - 2)::ₘcr') 2 3:=by
         by_cases hh1:h=1
         · subst hh1
           have h1in:1 ∈ (w' - 2)::ₘbr'∨1 ∈ (v' - 2)::ₘcr':=by
             by_contra hno;push Not at hno
             have hb2 : ∀ x ∈ (w' - 2)::ₘbr',2≤ x:=fun x hx => by
               have hpos:1≤ x :=
                 (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (mem_cons_of_mem hx'))
               have hne:x≠ 1:=fun heq => hno.1 (heq ▸ hx);omega
             have hc2 : ∀ y ∈ (v' - 2)::ₘcr',2≤ y:=fun y hy => by
               have hpos:1≤ y :=
                 (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (mem_cons_of_mem hy'))
               have hne:y≠ 1:=fun heq => hno.2 (heq ▸ hy);omega
             have hs1:=_h hb2;have hs2:=_h hc2;rw [sum_cons] at hbs hcs hs1 hs2;simp only [card_cons] at hrh' hs1 hs2;omega
           have hmt:=_ah (d - 2) (w:=2) (v:=3)
             (b_rem:=(w' - 2)::ₘbr') (c_rem:=(v' - 2)::ₘcr')
             (by simp only [card_cons] at hrh' ⊢;omega) (by omega) (by omega) (by omega)
             (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (mem_cons_of_mem hx')))
             (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (mem_cons_of_mem hy')))
             (by rw [sum_cons] at hbs ⊢;omega)
             (by rw [sum_cons] at hcs ⊢;omega)
             (by simp only [card_cons] at hrh' ⊢;omega) h1in
           exact _z rfl (by simp only [card_cons] at hrh' ⊢;omega)
             (_aR hmt)
         · exact ih (d - 2) (by omega) (h:=h - 1) (br:=(w' - 2)::ₘbr') (cr:=(v' - 2)::ₘcr')
             (by omega)
             (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (mem_cons_of_mem hx')))
             (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (mem_cons_of_mem hy')))
             (by rw [sum_cons] at hbs ⊢;omega)
             (by rw [sum_cons] at hcs ⊢;omega)
             (by simp only [card_cons] at hrh' ⊢;omega)
       have hl:=_aj 0 (d:=d - 2) (f:=d - 2) (by omega) le_rfl hprev
       have hl':=_z (d':=d) (f':=d) (by omega) (by omega) hl
       rwa [show w' - 2+2+0=w' by omega,show v' - 2+2+0=v' by omega] at hl'

     · by_cases h1b:1 ∈ br
       · obtain ⟨br',rfl⟩:=exists_cons_of_mem h1b
         have hv2 : ∃ v' ∈ cr,2≤ v':=by
           by_contra hno;push Not at hno
           have h1c : ∀ y ∈ cr,y=1:=fun y hy => by have:=hcrp y hy;have:=hno y hy;omega
           have hcs1:cr.sum=cr.card:=by rw [_g h1c];simp
           rw [card_cons] at hrh';omega
         rcases hv2 with ⟨v',hv'_m,hv'2⟩;obtain ⟨cr',rfl⟩:=exists_cons_of_mem hv'_m
         have hprev:=ih (d - 1) (by omega) (h:=h) (br:=br') (cr:=(v' - 1)::ₘcr') hh
           (fun x hx => hbrp x (mem_cons_of_mem hx))
           (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (mem_cons_of_mem hy')))
           (by rw [sum_cons] at hbs;omega)
           (by rw [sum_cons] at hcs ⊢;omega)
           (by simp only [card_cons] at hrh' ⊢;omega)
         have hl:=_ar (d:=d - 1) (f:=d - 1) (by omega) le_rfl hprev
         have hl':=_z (d':=d) (f':=d) (by omega) (by omega) hl
         rwa [show v' - 1+1=v' by omega] at hl'

       · by_cases h1c:1 ∈ cr
         · obtain ⟨cr',rfl⟩:=exists_cons_of_mem h1c
           have hw2 : ∃ w' ∈ br,2≤ w':=by
             by_contra hno;push Not at hno
             have h1b' : ∀ x ∈ br,x=1:=fun x hx => by have:=hbrp x hx;have:=hno x hx;omega
             have hbs1:br.sum=br.card:=by rw [_g h1b'];simp
             rw [card_cons] at hrh';omega
           rcases hw2 with ⟨w',hw'_m,hw'2⟩;obtain ⟨br',rfl⟩:=exists_cons_of_mem hw'_m
           have hprev:=ih (d - 1) (by omega) (h:=h) (br:=(w' - 1)::ₘbr') (cr:=cr') hh
             (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (mem_cons_of_mem hx')))
             (fun y hy => hcrp y (mem_cons_of_mem hy))
             (by rw [sum_cons] at hbs ⊢;omega)
             (by rw [sum_cons] at hcs;omega)
             (by simp only [card_cons] at hrh' ⊢;omega)
           have hl:=_Y (_ar (d:=d - 1) (f:=d - 1) (by omega) le_rfl (_Y hprev))
           have hl':=_z (d':=d) (f':=d) (by omega) (by omega) hl
           rwa [show w' - 1+1=w' by omega] at hl'

         · have hbr2 : ∀ x ∈ br,2≤ x:=fun x hx => by
             have:=hbrp x hx;have hn:x≠ 1:=fun heq => h1b (heq ▸ hx);omega
           have hcr2 : ∀ y ∈ cr,2≤ y:=fun y hy => by
             have:=hcrp y hy;have hn:y≠ 1:=fun heq => h1c (heq ▸ hy);omega
           by_cases hcr_all2 : ∀ y ∈ cr,y=2
           · by_cases h2b:2 ∈ br
             · obtain ⟨br',rfl⟩:=exists_cons_of_mem h2b
               have hcr_ge2:2≤ cr.card:=by
                 by_contra hlt
                 have hcr1':cr.card=1:=by omega
                 have hcs_eq:cr.sum=2:=by
                   rw [_g hcr_all2,hcr1'];rfl
                 have hd5:d=5:=by omega
                 rw [sum_cons] at hbs
                 have hbr'_ne:br'≠ 0:=by intro h0;subst h0;simp at hbs;omega
                 rcases exists_mem_of_ne_zero hbr'_ne with ⟨x,hx⟩;have hx2:=hbr2 x (mem_cons_of_mem hx);have hxle:=le_sum_of_mem hx;omega
               have hcr_cnt:2≤ cr.count 2:=by
                 rw [_g hcr_all2,count_replicate_self];exact hcr_ge2
               rcases _j (m:=cr) (v:=2) (k:=2) hcr_cnt with ⟨cr'',hcr_eq⟩;have hrep2:Multiset.replicate 2 2=(2::ₘ2::ₘ(0:Multiset ℕ)):=rfl;rw [hrep2,cons_add,cons_add,zero_add] at hcr_eq;subst hcr_eq
               have hprev:=ih (d - 2) (by omega) (h:=h) (br:=br') (cr:=2::ₘcr'') hh
                 (fun x hx => hbrp x (mem_cons_of_mem hx))
                 (fun y hy => hcrp y (mem_cons_of_mem hy))
                 (by rw [sum_cons] at hbs;omega)
                 (by rw [sum_cons] at hcs;omega)
                 (by simp only [card_cons] at hrh' ⊢;omega)
               exact _z (by omega) (by omega) (_aS hprev)
             · have hbr3 : ∀ x ∈ br,3≤ x:=fun x hx => by
                 have:=hbr2 x hx;have hn:x≠ 2:=fun heq => h2b (heq ▸ hx);omega
               by_cases hh1:h=1
               · subst hh1
                 have hcs_eq:cr.sum=2 * cr.card:=by
                   rw [_g hcr_all2];simp [mul_comm]
                 have hbr_ge:=_h hbr3
                 have hbr_c1:br.card=1:=by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr1;omega
                 have hcr_c1:cr.card=1:=by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr_c1;omega
                 have hd5:d=5:=by clear * - hcs hcs_eq hcr_c1;omega
                 rcases card_eq_one.mp hbr_c1 with ⟨x,rfl⟩;rcases card_eq_one.mp hcr_c1 with ⟨y,rfl⟩
                 have hx3:x=3:=by simp [hd5] at hbs;omega
                 have hy2:y=2:=by simp [hd5] at hcs;omega
                 subst hx3;subst hy2;exact _z hd5.symm hd5.symm _cq
               · exact _b1 (w0:=2) (v0:=3) (by omega) (by omega) (by omega) hbr3 hcr_all2 hbs hcs hrh'
                   (fun hlt hh' hXp hYp hXs' hYs' hrh' => ih _ hlt hh' hXp hYp hXs' hYs' hrh')
           ·
             have hbr_all2 : ∀ x ∈ br,x=2:=by
               intro x hx;by_contra hne
               have hx3:3≤ x:=by have:=hbr2 x hx;omega
               apply hcr_all2;intro y hy;by_contra hne2
               have hy3:3≤ y:=by have:=hcr2 y hy;omega
               exact h33 ⟨⟨x,hx,hx3⟩,⟨y,hy,hy3⟩⟩
             by_cases h2c:2 ∈ cr
             · obtain ⟨cr',rfl⟩:=exists_cons_of_mem h2c
               have hbr_ge2:2≤ br.card:=by
                 by_contra hlt
                 have hbr1':br.card=1:=by omega
                 have hbs_eq:br.sum=2:=by
                   rw [_g hbr_all2,hbr1'];rfl
                 have hd4:d=4:=by omega
                 rw [sum_cons] at hcs;omega
               have hbr_cnt:2≤ br.count 2:=by
                 rw [_g hbr_all2,count_replicate_self];exact hbr_ge2
               rcases _j (m:=br) (v:=2) (k:=2) hbr_cnt with ⟨br'',hbr_eq⟩;have hrep2:Multiset.replicate 2 2=(2::ₘ2::ₘ(0:Multiset ℕ)):=rfl;rw [hrep2,cons_add,cons_add,zero_add] at hbr_eq;subst hbr_eq
               have hprev:=ih (d - 2) (by omega) (h:=h) (br:=2::ₘbr'') (cr:=cr') hh
                 (fun x hx => hbrp x (mem_cons_of_mem hx))
                 (fun y hy => hcrp y (mem_cons_of_mem hy))
                 (by rw [sum_cons] at hbs;omega)
                 (by rw [sum_cons] at hcs;omega)
                 (by simp only [card_cons] at hrh' ⊢;omega)
               exact _z (by omega) (by omega)
                 (_Y (_aS (_Y hprev)))
             · have hcr3 : ∀ y ∈ cr,3≤ y:=fun y hy => by
                 have:=hcr2 y hy;have hn:y≠ 2:=fun heq => h2c (heq ▸ hy);omega
               by_cases hh1:h=1
               · subst hh1
                 have hbs_eq:br.sum=2 * br.card:=by
                   rw [_g hbr_all2];simp [mul_comm]
                 have hcr_ge:=_h hcr3
                 have hcr_c1:cr.card=1:=by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr1;omega
                 have hbr_c2:br.card=2:=by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr_c1;omega
                 have hd6:d=6:=by clear * - hbs hbs_eq hbr_c2;omega
                 rcases card_eq_one.mp hcr_c1 with ⟨y,rfl⟩
                 have hy3:y=3:=by simp [hd6] at hcs;omega
                 subst hy3
                 have hbr_eq:br={2,2}:=by
                   rw [_g hbr_all2,hbr_c2];rfl
                 subst hbr_eq;exact _z hd6.symm hd6.symm _c4
               · exact _Y (_b1 (d:=d) (h:=h) (w0:=3) (v0:=2) (by omega) (by omega) (by omega) hcr3 hbr_all2 hcs hbs
                   (by omega) (fun hlt hh' hXp hYp hXs' hYs' hrh' =>
                     _Y (ih _ hlt hh' hYp hXp hYs' hXs' (by omega))))

private lemma _cz :
   ∀ (d : ℕ) {h f : ℕ} {br cr:Multiset ℕ},
   1≤ h→ 2≤ f→ f≤ d →
   (∀ x ∈ br,1≤ x)→ (∀ y ∈ cr,1≤ y) →
   2+br.sum=d→ 2+cr.sum=d →
   (2::ₘbr).card+(2::ₘcr).card+2 * h=f+1 →
   _G d f (2::ₘbr) (2::ₘcr) 2 2:=by
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih =>
   intro h f br cr hh hf2 hfd hbrp hcrp hbs hcs hrh
   have hrh':br.card+cr.card+2 * h+1=f:=by
     rw [card_cons,card_cons] at hrh;omega
   by_cases hstar:br=0∨cr=0
   · rcases hstar with rfl | rfl
     · simp at hbs;omega
     · simp at hcs;omega
   · have hbr1:1≤ br.card:=card_pos.mpr (fun h0 => hstar (Or.inl h0));have hcr1:1≤ cr.card:=card_pos.mpr (fun h0 => hstar (Or.inr h0))

     by_cases hs2:f=d∧(2 ∈ cr∨2 ∈ br)
     · rcases hs2 with ⟨hfd_eq,h2c | h2b⟩
       · obtain ⟨cr',rfl⟩:=exists_cons_of_mem h2c
         have hplain:=_ae h (d:=d - 2) (f:=d - 2) (b:=br) (c:=2::ₘcr')
           hh (by omega) le_rfl (fun h0 => hstar (Or.inl h0)) (by simp)
           hbrp hcrp (by omega) (by omega) (by omega)
         exact _z (by omega) (by omega) (_an hplain)
       · obtain ⟨br',rfl⟩:=exists_cons_of_mem h2b
         have hplain:=_ae h (d:=d - 2) (f:=d - 2) (b:=cr) (c:=2::ₘbr')
           hh (by omega) le_rfl (fun h0 => hstar (Or.inr h0)) (by simp)
           hcrp hbrp (by omega) (by omega) (by omega)
         exact _z (by omega) (by omega) (_Y (_an hplain))

     · by_cases h1b:1 ∈ br
       · obtain ⟨br',rfl⟩:=exists_cons_of_mem h1b
         have hv2 : ∃ v' ∈ cr,2≤ v':=by
           by_contra hno;push Not at hno
           have h1c : ∀ y ∈ cr,y=1:=fun y hy => by have:=hcrp y hy;have:=hno y hy;omega
           have hcs1:cr.sum=cr.card:=by rw [_g h1c];simp
           rw [card_cons] at hrh';omega
         rcases hv2 with ⟨v',hv'_m,hv'2⟩;obtain ⟨cr',rfl⟩:=exists_cons_of_mem hv'_m
         have hprev:=ih (d - 1) (by omega) (h:=h) (f:=f - 1) (br:=br') (cr:=(v' - 1)::ₘcr')
           hh (by rw [card_cons,card_cons] at hrh';omega) (by omega)
           (fun x hx => hbrp x (mem_cons_of_mem hx))
           (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (mem_cons_of_mem hy')))
           (by rw [sum_cons] at hbs;omega)
           (by rw [sum_cons] at hcs ⊢;omega)
           (by simp only [card_cons] at hrh' ⊢;omega)
         have hl:=_ar (d:=d - 1) (f:=f - 1)
           (by rw [card_cons,card_cons] at hrh';omega) (by omega) hprev
         have hl':=_z (d':=d) (f':=f) (by omega) (by omega) hl
         rwa [show v' - 1+1=v' by omega] at hl'

       · by_cases h1c:1 ∈ cr
         · obtain ⟨cr',rfl⟩:=exists_cons_of_mem h1c
           have hw2 : ∃ w' ∈ br,2≤ w':=by
             by_contra hno;push Not at hno
             have h1b' : ∀ x ∈ br,x=1:=fun x hx => by have:=hbrp x hx;have:=hno x hx;omega
             have hbs1:br.sum=br.card:=by rw [_g h1b'];simp
             rw [card_cons] at hrh';omega
           rcases hw2 with ⟨w',hw'_m,hw'2⟩;obtain ⟨br',rfl⟩:=exists_cons_of_mem hw'_m
           have hprev:=ih (d - 1) (by omega) (h:=h) (f:=f - 1) (br:=(w' - 1)::ₘbr') (cr:=cr')
             hh (by rw [card_cons,card_cons] at hrh';omega) (by omega)
             (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (mem_cons_of_mem hx')))
             (fun y hy => hcrp y (mem_cons_of_mem hy))
             (by rw [sum_cons] at hbs ⊢;omega)
             (by rw [sum_cons] at hcs;omega)
             (by simp only [card_cons] at hrh' ⊢;omega)
           have hl:=_Y (_ar (d:=d - 1) (f:=f - 1)
             (by rw [card_cons,card_cons] at hrh';omega) (by omega) (_Y hprev))
           have hl':=_z (d':=d) (f':=f) (by omega) (by omega) hl
           rwa [show w' - 1+1=w' by omega] at hl'

         · have hbr2 : ∀ x ∈ br,2≤ x:=fun x hx => by
             have:=hbrp x hx;have hn:x≠ 1:=fun heq => h1b (heq ▸ hx);omega
           have hcr2 : ∀ y ∈ cr,2≤ y:=fun y hy => by
             have:=hcrp y hy;have hn:y≠ 1:=fun heq => h1c (heq ▸ hy);omega

           by_cases h2in:2 ∈ cr∨2 ∈ br
           · have hs1:f < d:=by
               by_contra hge;exact hs2 ⟨by omega,h2in⟩
             have hwa_step : ∀ (X Y:Multiset ℕ),1≤ X.card→ 1≤ Y.card →
                 (∀ x ∈ X,2≤ x)→ (∀ y ∈ Y,2≤ y) →
                 2+X.sum=d→ 2+Y.sum=d →
                 X.card+Y.card+2 * h+1=f→ (∃ w' ∈ X,3≤ w')→ 2 ∈ Y →
                 _G d f (2::ₘX) (2::ₘY) 2 2:=by
               intro X Y hX1 hY1 hX2 hY2 hXs hYs hrhXY hX3 h2Y;rcases hX3 with ⟨w',hw'_m,hw'3⟩;obtain ⟨Xr,rfl⟩:=exists_cons_of_mem hw'_m;obtain ⟨Yr,rfl⟩:=exists_cons_of_mem h2Y
               have hprev:_G (d - 2) (f - 1) (2::ₘ(w' - 2)::ₘXr) (2::ₘYr) 2 2:=by
                 by_cases hYr0:Yr=0
                 · subst hYr0;simp at hYs;omega
                 · exact ih (d - 2) (by omega) (h:=h) (f:=f - 1) (br:=(w' - 2)::ₘXr) (cr:=Yr)
                     hh (by rw [card_cons,card_cons] at hrhXY;omega) (by omega)
                     (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have:=hX2 x (mem_cons_of_mem hx');omega))
                     (fun y hy => by have:=hY2 y (mem_cons_of_mem hy);omega)
                     (by rw [sum_cons] at hXs ⊢;omega)
                     (by rw [sum_cons] at hYs;omega)
                     (by simp only [card_cons] at hrhXY ⊢;omega)
               have hl:=_bC (d:=d - 2) (f:=f - 1)
                 (by rw [card_cons,card_cons] at hrhXY;omega) (by omega) hprev
               have hl':=_z (d':=d) (f':=f) (by omega) (by omega) hl
               rwa [show w' - 2+2=w' by omega] at hl'
             have hpair:((∃ w' ∈ br,3≤ w')∧2 ∈ cr)∨((∃ v' ∈ cr,3≤ v')∧2 ∈ br):=by
               have hnot_both2 : ¬ ((∀ x ∈ br,x=2)∧(∀ y ∈ cr,y=2)):=by
                 rintro ⟨h1,h2⟩
                 have hbs2:br.sum=2 * br.card:=by rw [_g h1];simp [mul_comm]
                 have hcs2:cr.sum=2 * cr.card:=by rw [_g h2];simp [mul_comm]
                 omega
               rcases h2in with h2c | h2b
               · by_cases h3b : ∃ w' ∈ br,3≤ w'
                 · exact Or.inl ⟨h3b,h2c⟩
                 · push Not at h3b
                   have hbr_all2 : ∀ x ∈ br,x=2:=fun x hx => by have:=hbr2 x hx;have:=h3b x hx;omega
                   have h2b:2 ∈ br:=by
                     rcases exists_mem_of_ne_zero (card_pos.mp hbr1) with ⟨x,hx⟩;exact hbr_all2 x hx ▸ hx
                   have h3c : ∃ v' ∈ cr,3≤ v':=by
                     by_contra hno;push Not at hno
                     exact hnot_both2 ⟨hbr_all2,fun y hy => by have:=hcr2 y hy;have:=hno y hy;omega⟩
                   exact Or.inr ⟨h3c,h2b⟩
               · by_cases h3c : ∃ v' ∈ cr,3≤ v'
                 · exact Or.inr ⟨h3c,h2b⟩
                 · push Not at h3c
                   have hcr_all2 : ∀ y ∈ cr,y=2:=fun y hy => by have:=hcr2 y hy;have:=h3c y hy;omega
                   have h2c:2 ∈ cr:=by
                     rcases exists_mem_of_ne_zero (card_pos.mp hcr1) with ⟨y,hy⟩;exact hcr_all2 y hy ▸ hy
                   have h3b : ∃ w' ∈ br,3≤ w':=by
                     by_contra hno;push Not at hno
                     exact hnot_both2 ⟨fun x hx => by have:=hbr2 x hx;have:=hno x hx;omega,hcr_all2⟩
                   exact Or.inl ⟨h3b,h2c⟩
             rcases hpair with ⟨h3b,h2c⟩ | ⟨h3c,h2b⟩
             · exact hwa_step br cr hbr1 hcr1 hbr2 hcr2 hbs hcs hrh' h3b h2c
             · exact _Y (hwa_step cr br hcr1 hbr1 hcr2 hbr2 hcs hbs (by omega) h3c h2b)

           · push Not at h2in
             have hbr3 : ∀ x ∈ br,3≤ x:=fun x hx => by
               have:=hbr2 x hx;have hn:x≠ 2:=fun heq => h2in.2 (heq ▸ hx);omega
             have hcr3 : ∀ y ∈ cr,3≤ y:=fun y hy => by
               have:=hcr2 y hy;have hn:y≠ 2:=fun heq => h2in.1 (heq ▸ hy);omega
             rcases _aD (card_pos.mp hbr1) with ⟨mb,hmb_m,hmb_min⟩;rcases _aD (card_pos.mp hcr1) with ⟨mc,hmc_m,hmc_min⟩;have hmb3:3≤ mb:=hbr3 mb hmb_m;have hmc3:3≤ mc:=hcr3 mc hmc_m
             by_cases hh2:2≤ h
             · obtain ⟨br',rfl⟩:=exists_cons_of_mem hmb_m;obtain ⟨cr',rfl⟩:=exists_cons_of_mem hmc_m
               have hprev:=ih (d - 2) (by omega) (h:=h - 1) (f:=f - 2)
                 (br:=(mb - 2)::ₘbr') (cr:=(mc - 2)::ₘcr')
                 (by omega) (by rw [card_cons,card_cons] at hrh';omega) (by omega)
                 (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have:=hbr3 x (mem_cons_of_mem hx');omega))
                 (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have:=hcr3 y (mem_cons_of_mem hy');omega))
                 (by rw [sum_cons] at hbs ⊢;omega)
                 (by rw [sum_cons] at hcs ⊢;omega)
                 (by simp only [card_cons] at hrh' ⊢;omega)
               have hl:=_aj 0 (d:=d - 2) (f:=f - 2)
                 (by rw [card_cons,card_cons] at hrh';omega) (by omega) hprev
               have hl':=_z (d':=d) (f':=f) (by omega) (by omega) hl
               rwa [show mb - 2+2+0=mb by omega,show mc - 2+2+0=mc by omega] at hl'
             ·
               have hh1:h=1:=by omega
               subst hh1
               have hsolve : ∀ (X Y:Multiset ℕ) (m1 m2 : ℕ),
                   1≤ X.card→ 1≤ Y.card→ m1 ∈ X→ m2 ∈ Y →
                   (∀ x ∈ X,m1≤ x)→ (∀ y ∈ Y,m2≤ y) →
                   3≤ m1→ m1≤ m2→ 2+X.sum=d→ 2+Y.sum=d →
                   X.card+Y.card+3=f→ _G d f (2::ₘX) (2::ₘY) 2 2:=by
                 intro X Y m1 m2 hX1 hY1 hm1_m hm2_m hm1_min hm2_min hm1_3 hm12 hXs hYs hrhXY;obtain ⟨Xr,rfl⟩:=exists_cons_of_mem hm1_m;obtain ⟨Yr,rfl⟩:=exists_cons_of_mem hm2_m;set t:=m1 - 3;have hXge:=_h hm1_min;have hYge:=_h (fun y hy => hm12.trans (hm2_min y hy))
                 have ht_le:t≤ d - f:=by
                   have hK2:2≤ (m1::ₘXr).card+(m2::ₘYr).card:=by omega
                   have hm1_eq:m1=t+3:=by omega
                   have hle2:2 * (t+f)≤ 2 * d:=by
                     nlinarith only [hXge,hYge,hXs,hYs,hrhXY,hK2,hm1_eq]
                   omega
                 have hmt:=_ah (d - 2 - t) (w:=2) (v:=2)
                   (b_rem:=1::ₘXr) (c_rem:=(m2 - m1+1)::ₘYr)
                   (by simp only [card_cons] at hrhXY ⊢;omega) (by omega) (by omega) (by omega)
                   (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have:=hm1_min x (mem_cons_of_mem hx');omega))
                   (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have:=hm2_min y (mem_cons_of_mem hy');omega))
                   (by rw [sum_cons] at hXs ⊢;omega)
                   (by rw [sum_cons] at hYs ⊢;omega)
                   (by simp only [card_cons] at hrhXY ⊢;omega)
                   (Or.inl (mem_cons_self 1 Xr))
                 have hr0:_G (d - 2 - t) (f - 2) (2::ₘ1::ₘXr) (2::ₘ(m2 - m1+1)::ₘYr) 2 2 :=
                   _z rfl (by simp only [card_cons] at hrhXY ⊢;omega)
                     (_aR hmt)
                 have hl:=_aj t (d:=d - 2 - t) (f:=f - 2)
                   (by simp only [card_cons] at hrhXY;omega) (by omega) hr0
                 have hl':=_z (d':=d) (f':=f) (by omega) (by omega) hl
                 rwa [show 1+2+t=m1 by omega,show m2 - m1+1+2+t=m2 by omega] at hl'
               by_cases hle_m:mb≤ mc
               · exact hsolve br cr mb mc hbr1 hcr1 hmb_m hmc_m hmb_min hmc_min hmb3 hle_m hbs hcs hrh'
               · exact _Y (hsolve cr br mc mb hcr1 hbr1 hmc_m hmb_m hmc_min hmb_min hmc3
                   (by omega) hcs hbs (by omega))

private lemma _bE {d h f w v : ℕ} {br cr:Multiset ℕ}
   (hh:1≤ h) (hf2:2≤ f) (hfd:f≤ d)
   (hw1:1≤ w) (hv1:1≤ v) (hwv3:3≤ w+v)
   (hbrp : ∀ x ∈ br,1≤ x) (hcrp : ∀ y ∈ cr,1≤ y)
   (hbs:w+br.sum=d) (hcs:v+cr.sum=d)
   (hrh:(w::ₘbr).card+(v::ₘcr).card+2 * h=f+1) :
   _G d f (w::ₘbr) (v::ₘcr) w v:=by
 have hrh':br.card+cr.card+2 * h+1=f:=by
   rw [card_cons,card_cons] at hrh;omega

 by_cases hstar:br=0∨cr=0
 · rcases hstar with rfl | rfl
   · have hwd:w=d:=by simpa using hbs
     subst hwd
     exact _bi (_ae h hh hf2 hfd (by simp) (by simp)
       (fun x hx => by rw [Multiset.mem_singleton.mp hx];exact hw1)
       (fun y hy => (mem_cons.mp hy).elim (fun h' => by omega) (fun hy' => hcrp y hy'))
       (by simp) (by simpa using hcs) (by exact hrh))
   · have hvd:v=d:=by simpa using hcs
     subst hvd
     exact _Y (_bi (_ae h hh hf2 hfd (by simp) (by simp)
       (fun y hy => by rw [Multiset.mem_singleton.mp hy];exact hv1)
       (fun x hx => (mem_cons.mp hx).elim (fun h' => by omega) (fun hx' => hbrp x hx'))
       (by simp) (by simpa using hbs) (by rw [add_comm ({v}:Multiset ℕ).card];exact hrh)))
 · have hbr_ne:br≠ 0:=fun h0 => hstar (Or.inl h0);have hcr_ne:cr≠ 0:=fun h0 => hstar (Or.inr h0);have hbr1:1≤ br.card:=card_pos.mpr hbr_ne;have hcr1:1≤ cr.card:=card_pos.mpr hcr_ne

   by_cases hw_eq1:w=1
   · subst hw_eq1
     have hplain:=_ae h (d:=d - 1) (f:=f - 1) (b:=br) (c:=(v - 1)::ₘcr)
       hh (by omega) (by omega) hbr_ne (by simp) hbrp
       (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
       (by omega) (by rw [sum_cons];omega)
       (by rw [card_cons];omega)
     have hl:=_aP (d:=d - 1) (f:=f - 1) (by omega) (by omega) hplain
     have hl':=_z (d':=d) (f':=f) (by omega) (by omega) hl
     rwa [show v - 1+1=v by omega] at hl'
   · by_cases hv_eq1:v=1
     · subst hv_eq1
       have hplain:=_ae h (d:=d - 1) (f:=f - 1) (b:=cr) (c:=(w - 1)::ₘbr)
         hh (by omega) (by omega) hcr_ne (by simp) hcrp
         (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
         (by omega) (by rw [sum_cons];omega)
         (by rw [card_cons];omega)
       have hl:=_Y (_aP (d:=d - 1) (f:=f - 1) (by omega) (by omega) hplain)
       have hl':=_z (d':=d) (f':=f) (by omega) (by omega) hl
       rwa [show w - 1+1=w by omega] at hl'

     · by_cases h33:3≤ w∧3≤ v
       · rcases h33 with ⟨hw3,hv3⟩
         by_cases hh2:2≤ h
         · have hplain:=_ae (h - 1) (d:=d - 2) (f:=f - 2)
             (b:=(w - 2)::ₘbr) (c:=(v - 2)::ₘcr)
             (by omega) (by omega) (by omega) (by simp) (by simp)
             (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
             (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
             (by rw [sum_cons];omega) (by rw [sum_cons];omega)
             (by simp only [card_cons];omega)
           have hl:=_a8 (d:=d - 2) (f:=f - 2) (by omega) (by omega) hplain
           have hl':=_z (d':=d) (f':=f) (by omega) (by omega) hl
           rwa [show w - 2+2=w by omega,show v - 2+2=v by omega] at hl'
         ·
           have hh1:h=1:=by omega
           subst hh1;set B1:=(w - 2)::ₘbr;set C1:=(v - 2)::ₘcr;set g1:=(B1+C1).gcd;set K:=br.card+cr.card+1
           have hR4a:g1 * K≤ d - 2→ _G d f (w::ₘbr) (v::ₘcr) w v:=fun hgd => by
             have hmt:=_W (B1.card+C1.card) (d:=d - 2) rfl
               (by simp [B1]) (by simp [C1])
               (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
               (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
               (by simp [B1];omega) (by simp [C1];omega)
               (by rw [show B1.card+C1.card - 1=K by simp only [B1,C1,K,card_cons];omega];exact hgd)
             have hr0:_aF (d - 2) (f - 2) B1 C1 :=
               _R rfl (by simp only [B1,C1,card_cons];omega) (_ac hmt)
             have hl:=_a8 (d:=d - 2) (f:=f - 2) (by omega) (by omega) hr0
             have hl':=_z (d':=d) (f':=f) (by omega) (by omega) hl
             rwa [show w - 2+2=w by omega,show v - 2+2=v by omega] at hl'
           by_cases hg1_le:g1 * K≤ d - 2
           · exact hR4a hg1_le
           · have hg1_ge2:2≤ g1:=by
               by_contra hlt
               have hg1_pos:0 < g1:=_ap (by simp [B1]) (fun x hx => by
                 rcases mem_add.mp hx with h | h
                 · exact (mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                 · exact (mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
               have:g1=1:=by omega
               rw [this,one_mul] at hg1_le;omega
             have hw4:4≤ w:=by
               have:g1≤ w - 2:=_a7 (by omega) (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self (w - 2) br))))
               omega
             have hv4:4≤ v:=by
               have:g1≤ v - 2:=_a7 (by omega) (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self (v - 2) cr))))
               omega
             have hs1:f+1≤ d:=by
               have hge:=_h (s:=B1+C1) (m:=2) (fun x hx => by
                 have hpos:0 < x:=by
                   rcases mem_add.mp hx with h | h
                   · exact (mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                   · exact (mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy')
                 exact le_trans hg1_ge2 (_a7 hpos (gcd_dvd hx)))
               simp only [B1,C1,sum_add,sum_cons,card_add,card_cons] at hge;omega
             set B2:=(w - 3)::ₘbr;set C2:=(v - 3)::ₘcr;set g2:=(B2+C2).gcd
             have hcop:Nat.Coprime g1 g2:=by
               rw [Nat.coprime_iff_gcd_eq_one];set k:=Nat.gcd g1 g2
               have hk1:k ∣ w - 2:=(Nat.gcd_dvd_left g1 g2).trans
                 (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
               have hk2:k ∣ w - 3:=(Nat.gcd_dvd_right g1 g2).trans
                 (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
               have hk_dvd1:k ∣ 1:=by rw [show 1=(w - 2) - (w - 3) by omega];exact Nat.dvd_sub hk1 hk2
               exact Nat.eq_one_of_dvd_one hk_dvd1
             have hR4b:g2 * K≤ d - 3→ _G d f (w::ₘbr) (v::ₘcr) w v:=fun hgd => by
               have hmt:=_W (B2.card+C2.card) (d:=d - 3) rfl
                 (by simp [B2]) (by simp [C2])
                 (fun x hx => (mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
                 (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
                 (by simp [B2];omega) (by simp [C2];omega)
                 (by rw [show B2.card+C2.card - 1=K by simp only [B2,C2,K,card_cons];omega];exact hgd)
               have hr0:_aF (d - 3) (f - 2) B2 C2 :=
                 _R rfl (by simp only [B2,C2,card_cons];omega) (_ac hmt)
               have h1:=_a8 (d:=d - 3) (f:=f - 2) (by omega) (by omega) hr0
               have h2:=_aB 1 (d:=d - 3+2) (f:=f - 2+2) (by omega) h1
               have h2':=_z (d':=d) (f':=f) (by omega) (by omega) h2
               rwa [show w - 3+2+1=w by omega,show v - 3+2+1=v by omega] at h2'
             by_cases hg2_le:g2 * K≤ d - 3
             · exact hR4b hg2_le
             · exfalso
               have hg2_ge2:2≤ g2:=by
                 by_contra hlt
                 have hg2_pos:0 < g2:=_ap (by simp [B2]) (fun x hx => by
                   rcases mem_add.mp hx with h | h
                   · exact (mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                   · exact (mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
                 have:g2=1:=by omega
                 rw [this,one_mul] at hg2_le;omega
               have hrest_ge : ∀ x ∈ br+cr,g1 * g2≤ x:=fun x hx => by
                 have h1:g1 ∣ x:=gcd_dvd (by
                   rcases mem_add.mp hx with h | h
                   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
                 have h2:g2 ∣ x:=gcd_dvd (by
                   rcases mem_add.mp hx with h | h
                   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
                 have hxpos:0 < x:=by
                   rcases mem_add.mp hx with h | h;exact hbrp x h;exact hcrp x h
                 exact _a7 hxpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
               have hsum_rc:=_h hrest_ge;rw [sum_add,card_add] at hsum_rc
               have hw1_ge:g1≤ w - 2:=_a7 (by omega) (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
               have hv1_ge:g1≤ v - 2:=_a7 (by omega) (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _))))
               have hw2_ge:g2≤ w - 3:=_a7 (by omega) (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
               have hv2_ge:g2≤ v - 3:=_a7 (by omega) (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _))))
               have hmax3:3≤ g1∨3≤ g2:=by
                 by_contra hno;push Not at hno
                 have h1:g1=2:=by omega
                 have h2:g2=2:=by omega
                 rw [h1,h2] at hcop;exact absurd hcop (by decide)
               rcases hmax3 with hg1_3 | hg2_3
               · have hw2_ge':g2+3≤ w:=by omega
                 have hv2_ge':g2+3≤ v:=by omega
                 have h3g:3 * g2≤ g1 * g2:=Nat.mul_le_mul_right g2 hg1_3
                 have hsum3:(br.card+cr.card) * (3 * g2)≤ br.sum+cr.sum :=
                   le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                 have hle2:2 * (g2 * K+3)≤ 2 * d:=by
                   dsimp only [K];nlinarith only [hsum3,hw2_ge',hv2_ge',hbs,hcs]
                 exact hg2_le (by omega)
               · have hw1_ge':g1+2≤ w:=by omega
                 have hv1_ge':g1+2≤ v:=by omega
                 have h3g:3 * g1≤ g1 * g2:=by rw [mul_comm 3 g1];exact Nat.mul_le_mul_left g1 hg2_3
                 have hsum3:(br.card+cr.card) * (3 * g1)≤ br.sum+cr.sum :=
                   le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                 have hle2:2 * (g1 * K+2)≤ 2 * d:=by
                   dsimp only [K];nlinarith only [hsum3,hw1_ge',hv1_ge',hbs,hcs]
                 exact hg1_le (by omega)

       · have hw2_or_v2:w=2∨v=2:=by omega
         have hcase_w2 : ∀ {v0 : ℕ} {X Y:Multiset ℕ},2≤ v0 →
             1≤ X.card→ 1≤ Y.card→ (∀ x ∈ X,1≤ x)→ (∀ y ∈ Y,1≤ y) →
             2+X.sum=d→ v0+Y.sum=d→ X.card+Y.card+2 * h+1=f →
             _G d f (2::ₘX) (v0::ₘY) 2 v0:=by
           intro v0 X Y hv02 hX1 hY1 hXp hYp hXs hYs hrhXY
           by_cases hv4:4≤ v0
           · have hr0:_aF (d - 2) (f - 2) X (1::ₘ(v0 - 3)::ₘY):=by
               by_cases hh1:h=1
               · subst hh1
                 have hg1:(X+(1::ₘ(v0 - 3)::ₘY)).gcd=1 :=
                   _V (mem_add.mpr (Or.inr (mem_cons_self 1 _)))
                 have hmt:=_W (X.card+(1::ₘ(v0 - 3)::ₘY).card) (d:=d - 2) rfl
                   (card_pos.mp hX1) (by simp) hXp
                   (fun y hy => (mem_cons.mp hy).elim (fun h => by omega)
                     (fun hy1 => (mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                   (by omega) (by rw [sum_cons,sum_cons];omega)
                   (by rw [hg1,one_mul,card_cons,card_cons];omega)
                 exact _R rfl (by simp only [card_cons];omega) (_ac hmt)
               · exact _ae (h - 1) (d:=d - 2) (f:=f - 2)
                   (by omega) (by omega) (by omega) (card_pos.mp hX1) (by simp) hXp
                   (fun y hy => (mem_cons.mp hy).elim (fun h => by omega)
                     (fun hy1 => (mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                   (by omega) (by rw [sum_cons,sum_cons];omega)
                   (by simp only [card_cons];omega)
             exact _z (by omega) (by omega) (_cm (d:=d - 2) (f:=f - 2) (by omega) (by omega) hv4 hr0)
           · by_cases hv3:v0=3
             · subst hv3
               by_cases hs1:f < d
               · have hplain:=_ae h (d:=d - 2) (f:=f - 1) (b:=X) (c:=1::ₘY)
                   hh (by omega) (by omega) (card_pos.mp hX1) (by simp) hXp
                   (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hYp y hy'))
                   (by omega) (by rw [sum_cons];omega) (by rw [card_cons];omega)
                 have h1:=_aP (d:=d - 2) (f:=f - 1) (by omega) (by omega) hplain
                 have h2:=_aB 1 (d:=d - 2+1) (f:=f - 1+1) (by omega) h1
                 exact _z (by omega) (by omega) h2
               · exact _z rfl (by omega)
                   (_cp d hh hXp hYp hXs hYs (by simp only [card_cons];omega))
             · have hv_eq2:v0=2:=by omega
               subst hv_eq2
               exact _cz d hh hf2 hfd hXp hYp hXs hYs (by simp only [card_cons];omega)
         rcases hw2_or_v2 with rfl | rfl
         · exact hcase_w2 (by omega) hbr1 hcr1 hbrp hcrp hbs hcs hrh'
         · exact _Y (hcase_w2 (by omega) hcr1 hbr1 hcrp hbrp hcs hbs (by omega))

private lemma _t {d : ℕ} (p:Perm (Fin d))
   (L:List (List (Fin d))) (hp:p=_s L)
   (hnodup : ∀ l ∈ L,l.Nodup) (hlen : ∀ l ∈ L,2≤ l.length)
   (hdisj:L.Pairwise (fun l1 l2 => ∀ x ∈ l1,x ∉ l2)) :
   fullCycleType p=(L.map List.length:Multiset ℕ) +
     Multiset.replicate (d - (L.map List.length).sum) 1:=by
 subst hp;simp only [fullCycleType,_D L hnodup hlen hdisj,Multiset.sum_coe]

private def e2 (m:Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

private lemma _bL {d : ℕ} {p:Perm (Fin d)} {u:Fin d}
   (h2:oL p u=2):p (p u)=u∧p u≠ u:=by
 have hne:p u≠ u:=fun hf => by have:=(_u p u).mpr hf;omega
 have hcy:(p.cycleOf u).IsCycle:=Equiv.Perm.isCycle_cycleOf p hne
 have hord:orderOf (p.cycleOf u)=2:=by
   rw [Equiv.Perm.IsCycle.orderOf hcy,← _ax hne];exact h2
 have hpow:(p.cycleOf u) ^ 2=1:=by rw [← hord,pow_orderOf_eq_one]
 have hpp:(p ^ 2) u=u:=by
   have:=congrArg (fun q:Perm (Fin d) => q u) hpow;simpa [Equiv.Perm.cycleOf_pow_apply_self] using this
 exact ⟨by simpa [sq] using hpp,hne⟩

private lemma _aw {d : ℕ} {p:Perm (Fin d)} {u v:Fin d}
   (h2:oL p u=2) (hsc:p.SameCycle u v):v=u∨v=p u:=by
 rcases _bL h2 with ⟨hpp,_⟩;rcases hsc with ⟨k,rfl⟩
 have hpow : ∀ n : ℕ,(p ^ n) u=u∨(p ^ n) u=p u:=by
   intro n;induction n with
   | zero => exact Or.inl rfl
   | succ n ih =>
     rw [pow_succ',Perm.mul_apply];rcases ih with h | h
     · exact Or.inr (by rw [h])
     · exact Or.inl (by rw [h,hpp])
 have hinv:p⁻¹ u=p u:=by rw [inv_eq_iff_eq];exact hpp.symm
 cases k with
 | ofNat n => simpa using hpow n
 | negSucc n =>
   have hneg : ∀ m : ℕ,(p⁻¹ ^ m) u=u∨(p⁻¹ ^ m) u=p u:=by
     intro m;induction m with
     | zero => exact Or.inl rfl
     | succ m ih =>
       rw [pow_succ',Perm.mul_apply];rcases ih with h | h
       · exact Or.inr (by rw [h,hinv])
       · exact Or.inl (by rw [h,_U])
   simpa [zpow_negSucc,inv_pow] using hneg (n+1)

private lemma _aG {m : ℕ} (p:Perm (Fin m)) (u v:Fin m)
   {k : ℕ} {rest:Multiset ℕ} (_huv : ¬ p.SameCycle u v)
   (h:fullCycleType p=oL p u::ₘoL p v::ₘk::ₘrest) :
   ∃ w:Fin m,¬ p.SameCycle u w ∧ ¬ p.SameCycle v w∧oL p w=k:=by
 classical
 have hk_pos:0 < k:=_bh p k (by rw [h];simp)
 let S:=Finset.univ.filter (fun w:Fin m => oL p w=k);let U:Finset (Fin m):=if oL p u=k then _C p u else ∅;let V:Finset (Fin m):=if oL p v=k then _C p v else ∅;have hS_card:S.card=k * (fullCycleType p).count k:=(_L p k).symm
 have hcnt:(if oL p u=k then 1 else 0)+(if oL p v=k then 1 else 0)+1≤ (fullCycleType p).count k:=by
   rw [h];simp only [Multiset.count_cons]
   split_ifs <;> omega
 have hU_card:U.card=(if oL p u=k then 1 else 0) * k:=by
   dsimp [U];split_ifs with h1
   · rw [one_mul];exact h1
   · simp
 have hV_card:V.card=(if oL p v=k then 1 else 0) * k:=by
   dsimp [V];split_ifs with h1
   · rw [one_mul];exact h1
   · simp
 have hUV_le:(U ∪ V).card≤ U.card+V.card:=Finset.card_union_le U V
 have hlt:(U ∪ V).card < S.card:=by
   rw [hS_card]
   have hmul:((if oL p u=k then 1 else 0)+(if oL p v=k then 1 else 0)+1) * k ≤
       (fullCycleType p).count k * k:=Nat.mul_le_mul_right k hcnt
   rw [Nat.mul_comm k]
   have hexp:((if oL p u=k then 1 else 0)+(if oL p v=k then 1 else 0)+1) * k =
       U.card+V.card+k:=by
     rw [hU_card,hV_card];ring
   omega
 obtain ⟨w,hwS,hwUV⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt;have hwk:oL p w=k:=(mem_filter.mp hwS).2
 have hnuw : ¬ p.SameCycle u w:=by
   intro hsc;have hou:oL p u=k:=(_b hsc).trans hwk;apply hwUV
   exact Finset.mem_union_left V (by simp [U,hou,_k,hsc])
 have hnvw : ¬ p.SameCycle v w:=by
   intro hsc;have hov:oL p v=k:=(_b hsc).trans hwk;apply hwUV
   exact Finset.mem_union_right U (by simp [V,hov,_k,hsc])
 exact ⟨w,hnuw,hnvw,hwk⟩

private def _B (d : ℕ) (b c:Multiset ℕ) (w₁ v₁ w₂ v₂ : ℕ):Prop :=
 ∃ x y z:Perm (Fin d),∃ u₁ u₂ : Fin d,
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u₁ = w₁ ∧ oL z u₁ = v₁ ∧
   oL y u₂ = w₂ ∧ oL z u₂ = v₂ ∧
   ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂

private def _bw (d : ℕ) (a b c:Multiset ℕ) (w₁ v₁ w₂ v₂ : ℕ):Prop :=
 ∃ x y z:Perm (Fin d),∃ u₁ u₂ : Fin d,
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
   oL y u₁ = w₁ ∧ oL z u₁ = v₁ ∧
   oL y u₂ = w₂ ∧ oL z u₂ = v₂ ∧
   ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂

private lemma _ai {d d' : ℕ} (hd:d=d') {b c:Multiset ℕ}
   {w₁ v₁ w₂ v₂ : ℕ} (h:_B d b c w₁ v₁ w₂ v₂) :
   _B d' b c w₁ v₁ w₂ v₂ := by
 subst hd;exact h

private lemma _av {d : ℕ} {b c:Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
   (h:_B d b c w₁ v₁ w₂ v₂) :
   _B d b c w₂ v₂ w₁ v₁ := by
 rcases h with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hy2,hz2,hny,hnz⟩
 exact ⟨x,y,z,u₂,u₁,hxyz,htr,hfx,hfy,hfz,hy2,hz2,hy1,hz1,
   fun hc => hny hc.symm,fun hc => hnz hc.symm⟩

private lemma _aJ {d : ℕ} {b c:Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
   (h:_B d b c w₁ v₁ w₂ v₂) :
   _B d c b v₁ w₁ v₂ w₂ := by
 rcases h with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hy2,hz2,hny,hnz⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:g⁻¹ ∈ ({g⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:g⁻¹ ∈ ({x⁻¹,z⁻¹,g⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:g⁻¹ ∈ ({x⁻¹,g⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   intro i j;rcases htr i j with ⟨g,hg,hij⟩;exact ⟨g,hsub hg,hij⟩
 have hfx':fullCycleType x⁻¹ =
     (c.card+b.card - 1)::ₘMultiset.replicate (d - (c.card+b.card - 1)) 1:=by
   rw [_F,hfx,add_comm c.card b.card]
 exact ⟨x⁻¹,z⁻¹,y⁻¹,u₁,u₂,hxyz',htr',hfx',
   by rw [_F,hfz],by rw [_F,hfy],
   by rw [_bK,hz1],by rw [_bK,hy1],
   by rw [_bK,hz2],by rw [_bK,hy2],
   fun hc => hnz ((_aa z u₁ u₂).mp hc),
   fun hc => hny ((_aa y u₁ u₂).mp hc)⟩

private lemma _bj {d : ℕ} {b c:Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
   (h:_B d b c w₁ v₁ w₂ v₂) :
   _bw d ((b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1)
     b c w₁ v₁ w₂ v₂ := by
 rcases h with ⟨x,y,z,u₁,u₂,rest⟩;exact ⟨x,y,z,u₁,u₂,rest⟩

private lemma _o (a b : ℕ):({a,b}:Multiset ℕ)={a}+{b}:=by
 rw [singleton_add];rfl

private lemma _bU {α : Type*} [DecidableEq α] (S:Finset α) (a:Perm α)
   (hmaps : ∀ v ∈ S,a v ∈ S) {u : α} (hu:u ∈ S):a⁻¹ u ∈ S:=by
 have hsub:S.image a ⊆ S:=by
   intro w hw;rcases mem_image.mp hw with ⟨v,hv,rfl⟩;exact hmaps v hv
 have hcard:S.card≤ (S.image a).card:=by
   rw [card_image_of_injective S a.injective]
 have heq:S.image a=S:=eq_of_subset_of_card_le hsub hcard
 have hu':u ∈ S.image a:=by rw [heq];exact hu
 rcases mem_image.mp hu' with ⟨v,hv,hav⟩;rw [← hav,_U];exact hv

private lemma _bz {d f : ℕ} {x:Perm (Fin d)}
   (hfx:fullCycleType x=f::ₘMultiset.replicate (d - f) 1)
   {v:Fin d} (hxv:x v≠ v):oL x v=f:=by
 have hmem:oL x v ∈ fullCycleType x:=_a6 x v;rw [hfx,mem_cons] at hmem;rcases hmem with h | h
 · exact h
 · exfalso;have h1:oL x v=1:=Multiset.eq_of_mem_replicate h;exact hxv ((_u x v).mp h1)

private lemma _aY {d : ℕ} {p:Perm (Fin d)} {u:Fin d}
   (h2:oL p u=2):p (p u)=u:=by
 have hne:p u≠ u:=fun h => by have:=(_u p u).mpr h;omega
 have hsc:p.SameCycle u (p (p u)):=_Z (k:=2) (by simp [pow_two])
 rcases _aw h2 hsc with h | h
 · exact h
 · exact absurd (p.injective h) hne

private lemma _aE (M:Multiset ℕ)
   (hpos : ∀ x ∈ M,0 < x):2 * M.card≤ M.sum+M.count 1:=by
 induction M using induction_on with
 | empty => simp
 | cons a s ih =>
   have ha:0 < a:=hpos a (mem_cons_self a s);have ih':=ih (fun x hx => hpos x (mem_cons_of_mem hx))
   by_cases ha1:a=1
   · subst ha1;simp only [card_cons,sum_cons,Multiset.count_cons_self];omega
   · simp only [card_cons,sum_cons,
       count_cons_of_ne (Ne.symm ha1)]
     omega

private lemma _bI {d : ℕ} {x y z:Perm (Fin d)}
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   {u₁ u₂ : Fin d} (hnz : ¬ z.SameCycle u₁ u₂) :
   ∃ u:Fin d,z.SameCycle u₁ u∧x (y u)≠ y u:=by
 by_contra hall
 push Not at hall
 have hy_eq_zinv : ∀ u:Fin d,z.SameCycle u₁ u→ y u=z⁻¹ u:=by
   intro u hu
   have h1:(x * y * z) (z⁻¹ u)=z⁻¹ u:=by rw [hxyz];rfl
   simp only [Perm.mul_apply,_w] at h1;rw [hall u hu] at h1;exact h1
 have hstab : ∀ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),
     ∀ u:Fin d,z.SameCycle u₁ u→ z.SameCycle u₁ (g u):=by
   intro g hg
   induction hg using closure_induction with
   | mem g hg =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];intro u hu;have hzu:z.SameCycle u₁ (z u):=hu.trans ⟨1,rfl⟩
       have hyzu:y (z u)=u:=by rw [hy_eq_zinv (z u) hzu,_U]
       have h1:x u=u:=by
         have:=hall (z u) hzu;rwa [hyzu] at this
       rwa [h1]
     · rw [hg];intro u hu;rw [hy_eq_zinv u hu];exact hu.trans ⟨-1,rfl⟩
     · rw [hg];intro u hu;exact hu.trans ⟨1,rfl⟩
   | one => intro u hu;exact hu
   | mul a b _ _ ha hb => intro u hu;exact ha (b u) (hb u hu)
   | inv a _ ha =>
     intro u hu
     have hmaps : ∀ v ∈ _C z u₁,a v ∈ _C z u₁ :=
       fun v hv => _k.mpr (ha v (_k.mp hv))
     exact _k.mp (_bU (_C z u₁) a hmaps (_k.mpr hu))
 rcases htr u₁ u₂ with ⟨g,hg,hgu⟩
 exact hnz (by rw [← hgu];exact hstab g hg u₁ (SameCycle.refl z u₁))

private lemma _ce {d : ℕ} {x y z:Perm (Fin d)}
   (hxyz:x * y * z=1) (htr:Transitive x y z) (hd3:3≤ d)
   {u:Fin d} (hy2:oL y u=2) (hz2:oL z u=2) :
   x u≠ u∧x (z u)≠ z u:=by
 have hzu_ne:z u≠ u:=fun h => by
   have:=(_u z u).mpr h;omega
 have hzzu:z (z u)=u:=_aY hz2;have hyyu:y (y u)=u:=_aY hy2
 have hinv_aux:y u≠ z u:=by
   intro hyz
   have hinv : ∀ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),
       g u=u∨g u=z u:=by
     have hset : ∀ g ∈ ({x,y,z}:Set (Perm (Fin d))),
         (g u=u∨g u=z u)∧(g (z u)=u∨g (z u)=z u):=by
       intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
       · rw [hg]
         have hx1:x (z u)=z u:=by
           have h2:(x * y * z) (z u)=z u:=by rw [hxyz];rfl
           simp only [Perm.mul_apply,hzzu,hyz] at h2;exact h2
         have hx0:x u=u:=by
           have h1:(x * y * z) u=u:=by rw [hxyz];rfl
           simp only [Perm.mul_apply,← hyz,hyyu] at h1;exact h1
         exact ⟨Or.inl hx0,Or.inr hx1⟩
       · rw [hg];exact ⟨Or.inr hyz,Or.inl (by rw [← hyz,hyyu])⟩
       · rw [hg];exact ⟨Or.inr rfl,Or.inl hzzu⟩
     let S:Set (Fin d):={u,z u}
     have hstab : ∀ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),
         g u ∈ S∧g (z u) ∈ S:=by
       intro g hg
       induction hg using closure_induction with
       | mem g hg =>
         rcases hset g hg with ⟨h1,h2⟩
         exact ⟨by simpa [S] using h1,by simpa [S] using h2⟩
       | one => exact ⟨by simp [S],by simp [S]⟩
       | mul a b _ _ ha hb =>
         constructor
         · simp only [Perm.mul_apply]
           rcases hb.1 with hb1 | hb1 <;> rw [hb1]
           · exact ha.1
           · exact ha.2
         · simp only [Perm.mul_apply]
           rcases hb.2 with hb2 | hb2 <;> rw [hb2]
           · exact ha.1
           · exact ha.2
       | inv a _ ha =>
         have hsurj : ∀ t ∈ S,∃ s ∈ S,a s=t:=by
           by_cases h1:a u=u
           · have h2:a (z u)=z u:=by
               rcases ha.2 with h2 | h2
               · exact absurd (a.injective (h2.trans h1.symm)) hzu_ne
               · exact h2
             intro t ht;rcases ht with ht | ht
             · rw [ht];exact ⟨u,Or.inl rfl,h1⟩
             · rw [ht];exact ⟨z u,Or.inr rfl,h2⟩
           · have h1':a u=z u:=(ha.1).resolve_left h1
             have h2:a (z u)=u:=by
               rcases ha.2 with h2 | h2
               · exact h2
               · exact absurd (a.injective (h2.trans h1'.symm)) hzu_ne
             intro t ht;rcases ht with ht | ht
             · rw [ht];exact ⟨z u,Or.inr rfl,h2⟩
             · rw [ht];exact ⟨u,Or.inl rfl,h1'⟩
         constructor
         · rcases hsurj u (Or.inl rfl) with ⟨s,hs,has⟩;rw [← has,_U];exact hs
         · rcases hsurj (z u) (Or.inr rfl) with ⟨s,hs,has⟩;rw [← has,_U];exact hs
     intro g hg;exact (hstab g hg).1
   have hex : ∃ v:Fin d,v≠ u∧v≠ z u:=by
     by_contra hall
     push Not at hall
     have hcard:Fintype.card (Fin d)≤ ({u,z u}:Finset (Fin d)).card:=by
       refine Finset.card_le_card ?_;intro v _;simp only [mem_insert,mem_singleton]
       by_cases h1:v=u
       · exact Or.inl h1
       · exact Or.inr (hall v h1)
     have hle2:({u,z u}:Finset (Fin d)).card≤ 2:=Finset.card_le_two;simp only [Fintype.card_fin] at hcard;omega
   rcases hex with ⟨v,hvu,hvz⟩;rcases htr u v with ⟨g,hg,hguv⟩
   rcases hinv g hg with h1 | h1 <;> rw [hguv] at h1
   · exact hvu h1
   · exact hvz h1
 constructor
 · intro hxu
   have h1:(x * y * z) u=u:=by rw [hxyz];rfl
   simp only [Perm.mul_apply] at h1;have hyzu:y (z u)=u:=x.injective (h1.trans hxu.symm)
   have hyz:y u=z u:=y.injective (by rw [hyyu,hyzu])
   exact hinv_aux hyz
 · intro hxzu
   have h1:(x * y * z) (z u)=z u:=by rw [hxyz];rfl
   simp only [Perm.mul_apply,hzzu] at h1;have hyz:y u=z u:=x.injective (h1.trans hxzu.symm);exact hinv_aux hyz

private lemma _be {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem:Multiset ℕ}
   (hfd:b_rem.card+c_rem.card+3≤ d)
   (ht:_B d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂) :
   _B (d+1) ((w₁ + 1)::ₘw₂ ::ₘ b_rem) ((v₁ + 1)::ₘv₂ ::ₘ c_rem)
     (w₁ + 1) (v₁ + 1) w₂ v₂ := by
 rcases ht with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hy2,hz2,hny,hnz⟩
 obtain ⟨hxyz',htr',hfx',hfy',hfz',hy_ne,hy_eq,hz_ne,hz_eq⟩ :=
   _bX hxyz htr u₁
 have hcard:(w₁ ::ₘ w₂ ::ₘ b_rem).card+(v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 =
     b_rem.card+c_rem.card+3:=by
   simp only [card_cons];omega
 have hcard':((w₁ + 1)::ₘw₂ ::ₘ b_rem).card+((v₁ + 1)::ₘv₂ ::ₘ c_rem).card - 1 =
     b_rem.card+c_rem.card+3:=by
   simp only [card_cons];omega
 refine ⟨_,_,_,u₁.succ,u₂.succ,hxyz',htr',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [hcard',hfx',hfx,hcard]
   have hrep:d+1 - (b_rem.card+c_rem.card+3) =
       (d - (b_rem.card+c_rem.card+3))+1:=by omega
   rw [hrep,replicate_add,Multiset.replicate_one,cons_add]
 · rw [hfy,hy1] at hfy'
   have hc:fullCycleType (swap u₁.succ 0 * _i y)+{w₁} =
       ((w₁ + 1)::ₘw₂ ::ₘ b_rem)+{w₁}:=by
     rw [hfy'];simp only [← singleton_add];abel
   exact add_right_cancel hc
 · rw [hfz,hz1] at hfz'
   have hc:fullCycleType (_i z * swap u₁.succ 0)+{v₁} =
       ((v₁ + 1)::ₘv₂ ::ₘ c_rem)+{v₁}:=by
     rw [hfz'];simp only [← singleton_add];abel
   exact add_right_cancel hc
 · rw [(hy_eq u₁ (SameCycle.refl y u₁)).1,hy1]
 · rw [(hz_eq u₁ (SameCycle.refl z u₁)).1,hz1]
 · rw [(hy_ne u₂ hny).1,hy2]
 · rw [(hz_ne u₂ hnz).1,hz2]
 · exact (hy_ne u₂ hny).2
 · exact (hz_ne u₂ hnz).2

private lemma _bf {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw₁ : 2≤ w₁) (hdf:b_rem.card+c_rem.card+4=d)
   (ht:_B (d - 1) ((w₁ - 1)::ₘw₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem)
     (w₁ - 1) v₁ w₂ v₂) :
   _B d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ (1::ₘc_rem)) w₁ v₁ w₂ v₂ := by
 rcases ht with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hy2,hz2,hny,hnz⟩
 have hcard_old:((w₁ - 1)::ₘw₂ ::ₘ b_rem).card+(v₁ ::ₘ v₂ ::ₘ c_rem).card - 1=d - 1:=by
   simp only [card_cons];omega
 rw [hcard_old,Nat.sub_self,replicate_zero] at hfx;have hox:oL x (y u₁)=d - 1:=_v hfx (y u₁)
 obtain ⟨hxyz',htr',hfx',hfy',hfz',_,_,_,hy_ne,hy_eq,hz_eq⟩ :=
   _by hxyz htr u₁
 apply _ai (show (d - 1)+1=d by omega)
 have hcard_new:(w₁ ::ₘ w₂ ::ₘ b_rem).card+(v₁ ::ₘ v₂ ::ₘ (1::ₘc_rem)).card - 1 =
     (d - 1)+1:=by
   simp only [card_cons];omega
 refine ⟨_,_,_,u₁.succ,u₂.succ,hxyz',htr',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [hcard_new,Nat.sub_self,replicate_zero];rw [hfx,hox] at hfx'
   exact add_right_cancel (by rw [hfx'];simp only [← singleton_add];abel)
 · rw [hfy,hy1,show w₁ - 1+1=w₁ by omega] at hfy'
   have hc:fullCycleType (_i y * swap u₁.succ 0)+{w₁ - 1} =
       (w₁ ::ₘ w₂ ::ₘ b_rem)+{w₁ - 1}:=by
     rw [hfy'];simp only [← singleton_add];abel
   exact add_right_cancel hc
 · rw [hfz',hfz];simp only [← singleton_add];abel
 · rw [(hy_eq u₁ (SameCycle.refl y u₁)).1,hy1];omega
 · rw [(hz_eq u₁).1,hz1]
 · rw [(hy_ne u₂ hny).1,hy2]
 · rw [(hz_eq u₂).1,hz2]
 · exact (hy_ne u₂ hny).2
 · intro hsc;exact hnz (((hz_eq u₁).2 u₂).mp hsc)

private lemma _ca {d v₁ w₂ v₂ : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv₁ : 2≤ v₁) (_hw₂ : 1≤ w₂) (_hv₂ : 1≤ v₂)
   (hfd:b_rem.card+c_rem.card+3≤ d)
   (ht:_I (d - 1) (w₂ ::ₘ b_rem) (v₂ ::ₘ (v₁ - 1)::ₘc_rem) w₂ v₂) :
   _B d (1::ₘw₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) 1 v₁ w₂ v₂ := by
 rcases ht with ⟨x,y,z,u₂,hxyz,htr,hfx,hfy,hfz,hy2,hz2⟩
 obtain ⟨u₁,hnz_u2,hzu₁⟩ :=
   _E z u₂ (k:=v₁ - 1) (rest:=c_rem) (by rw [hz2];exact hfz)
 have hnz : ¬ z.SameCycle u₁ u₂ := fun h => hnz_u2 h.symm;rcases _bI hxyz htr hnz with ⟨u,hsc_u,hxyu⟩
 have hzu:oL z u=v₁ - 1:=by rw [← _b hsc_u,hzu₁]
 have hnz' : ¬ z.SameCycle u u₂ := fun h => hnz (hsc_u.trans h)
 have hf_old:(w₂ ::ₘ b_rem).card+(v₂ ::ₘ (v₁ - 1)::ₘc_rem).card - 1 =
     b_rem.card+c_rem.card+2:=by
   simp only [card_cons];omega
 have hox:oL x (y u)=b_rem.card+c_rem.card+2:=by
   rw [hf_old] at hfx;exact _bz hfx hxyu
 obtain ⟨hxyz',htr',hfx',hfy',hfz',hy0,hz0,hsc0,hz_ne,_,hy_eq⟩ :=
   _aT hxyz htr u
 apply _ai (show (d - 1)+1=d by omega)
 have hcard':(1::ₘw₂ ::ₘ b_rem).card+(v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 =
     b_rem.card+c_rem.card+3:=by
   simp only [card_cons];omega
 refine ⟨_,_,_,(0:Fin ((d - 1)+1)),u₂.succ,hxyz',htr',?_,?_,?_,hy0,?_,?_,?_,?_,?_⟩
 · rw [hf_old] at hfx;rw [hcard'];rw [hfx,hox] at hfx'
   have hrep:(d - 1)+1 - (b_rem.card+c_rem.card+3) =
       d - 1 - (b_rem.card+c_rem.card+2):=by omega
   rw [hrep]
   have hc:fullCycleType (_i x * swap (y u).succ 0)+{b_rem.card+c_rem.card+2} =
       ((b_rem.card+c_rem.card+3) ::ₘ
         Multiset.replicate (d - 1 - (b_rem.card+c_rem.card+2)) 1) +
       {b_rem.card+c_rem.card+2}:=by
     rw [hfx'];simp only [← singleton_add];abel
   exact add_right_cancel hc
 · rw [hfy',hfy];simp only [← singleton_add];abel
 · rw [hfz,hzu,show v₁ - 1+1=v₁ by omega] at hfz'
   have hc:fullCycleType (swap u.succ 0 * _i z)+{v₁ - 1} =
       (v₁ ::ₘ v₂ ::ₘ c_rem)+{v₁ - 1}:=by
     rw [hfz'];simp only [← singleton_add];abel
   exact add_right_cancel hc
 · rw [hz0,hzu];omega
 · rw [(hy_eq u₂).1,hy2]
 · rw [(hz_ne u₂ hnz').1,hz2]
 · exact fun hsc => _e y u₂ hsc.symm
 · intro hsc;exact (hz_ne u₂ hnz').2 (hsc0.trans hsc)

private lemma _cx {d : ℕ} {b_rem c_rem:Multiset ℕ}
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbs:2+2+b_rem.sum=d) (hcs:2+2+c_rem.sum=d)
   (hfd:b_rem.card+c_rem.card+3≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem) :
   _B d (2::ₘ2::ₘb_rem) (2::ₘ2::ₘc_rem) 2 2 2 2:=by
 have hd_ge5:5≤ d:=by
   rcases h1 with h1b | h1c
   · have:=le_sum_of_mem h1b;omega
   · have:=le_sum_of_mem h1c;omega
 have hf_sub:3≤ b_rem.card+c_rem.card+1:=by
   rcases h1 with h1b | h1c
   · have hc1:1≤ b_rem.card:=card_pos.mpr (_S h1b)
     have hc2:1≤ c_rem.card:=by
       by_contra h0
       have hc0:c_rem=0:=card_eq_zero.mp (by omega)
       subst hc0;simp at hcs;have:=le_sum_of_mem h1b;omega
     omega
   · have hc1:1≤ c_rem.card:=card_pos.mpr (_S h1c)
     have hc2:1≤ b_rem.card:=by
       by_contra h0
       have hb0:b_rem=0:=card_eq_zero.mp (by omega)
       subst hb0;simp at hbs;have:=le_sum_of_mem h1c;omega
     omega
 have hcard':(2::ₘ2::ₘb_rem).card+(2::ₘ2::ₘc_rem).card - 1 =
     b_rem.card+c_rem.card+3:=by
   simp only [card_cons];omega
 have hrep:(d - 2)+2 - (b_rem.card+c_rem.card+3) =
     d - 2 - (b_rem.card+c_rem.card+1):=by omega
 have hsub:_I (d - 2) (2::ₘb_rem) (2::ₘc_rem) 2 2 :=
   _ah (d - 2) hf_sub (by omega) (by omega) (by omega)
     hbr_pos hcr_pos (by omega) (by omega) (by omega) h1
 rcases hsub with ⟨x,y,z,a,hxyz,htr,hfx,hfy,hfz,hya,hza⟩;set b:=z a
 have hab:a≠ b:=fun h => by
   have:=(_u z a).mpr h.symm;omega
 have hzb:z b=a:=_aY hza
 have ⟨hxa,hxb⟩:=_ce hxyz htr (by omega) hya hza
 have hf_old:(2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hf_old] at hfx;have hoxa:oL x a=b_rem.card+c_rem.card+1:=_bz hfx hxa
 have hsc_ab:x.SameCycle a b:=by
   by_contra hns
   exact hxb (_b6 (by omega) hfx hoxa b hns)
 obtain ⟨hxyz',htr',hfy',hfz',hyp0,hzp0,hy_old,_,hfx_same,_⟩ :=
   _bv hxyz htr hab rfl hzb
 apply _ai (show (d - 2)+2=d by omega)
 let p0:Fin ((d - 2)+2):=0;let p1:Fin ((d - 2)+2):=(0:Fin ((d - 2)+1)).succ;let a':Fin ((d - 2)+2):=a.succ.succ;let b':Fin ((d - 2)+2):=b.succ.succ;let x':=swap b' p0 * swap a' p1 * _i (_i x);let y':=_i (_i y) * swap p0 p1;let z':=(swap b' p0 * _i (_i z) * swap b' p0) * swap b' p1;have hp01:p0≠ p1:=(Fin.succ_ne_zero _).symm;have ha'0:a'≠ p0:=Fin.succ_ne_zero _;have hb'0:b'≠ p0:=Fin.succ_ne_zero _;have ha'1:a'≠ p1:=fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h);have hb'1:b'≠ p1:=fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h);have ha'b':a'≠ b':=fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
 have hyp0_val:y' p0=p1:=by
   simp only [y',Perm.mul_apply,swap_apply_left,p1,_A,_H]
 have hyp1_val:y' p1=p0:=by
   simp only [y',Perm.mul_apply,swap_apply_right,p0,_H]
 have hyp1:oL y' p1=2:=by
   rw [← _b ⟨1,by simpa using hyp0_val⟩,hyp0]
 have hya':oL y' a'=2:=by rw [hy_old a,hya]
 have hny : ¬ y'.SameCycle p1 a':=by
   intro hsc;rcases _aw hyp1 hsc with h | h
   · exact ha'1 h
   · rw [hyp1_val] at h;exact ha'0 h
 have hz_p0:z' p0=a':=by
   simp only [z',Perm.mul_apply,swap_apply_of_ne_of_ne hb'0.symm hp01,swap_apply_right]
   have:_i (_i z) b'=a':=by simp only [b',a',_A,hzb]
   rw [this,swap_apply_of_ne_of_ne ha'b' ha'0]
 have hz_p1:z' p1=b':=by
   simp only [z',Perm.mul_apply,swap_apply_right,swap_apply_left]
   have:_i (_i z) p0=p0:=by simp only [p0,_H]
   rw [this,swap_apply_right]
 have hz_b':z' b'=p1:=by
   simp only [z',Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
   have:_i (_i z) p1=p1:=by simp only [p1,_A,_H]
   rw [this,swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
 have hza':oL z' a'=2:=by
   rw [← _b ⟨1,by simpa using hz_p0⟩,hzp0]
 have hzp1:oL z' p1=2 :=
   _a4 (by rw [hz_p1];exact hb'1) (by rw [hz_p1,hz_b'])
 have hnz : ¬ z'.SameCycle p1 a':=by
   intro hsc;rcases _aw hzp1 hsc with h | h
   · exact ha'1 h
   · rw [hz_p1] at h;exact ha'b' h
 refine ⟨x',y',z',p1,a',hxyz',htr',?_,?_,?_,hyp1,hzp1,hya',hza',hny,hnz⟩
 · rw [hcard',hrep];have hfx_s:=hfx_same hsc_ab;rw [hoxa,hfx] at hfx_s
   have hc:fullCycleType x'+{b_rem.card+c_rem.card+1} =
       ((b_rem.card+c_rem.card+3) ::ₘ
         Multiset.replicate (d - 2 - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card+1}:=by
     rw [hfx_s];simp only [← singleton_add];abel
   exact add_right_cancel hc
 · rw [hfy',hfy]
 · rw [hfz',hfz]

private lemma _aM {d v₁ w₂ v₂ : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv₁ : 2≤ v₁) (hw₂ : 1≤ w₂) (hv₂ : 1≤ v₂) (hwv2:3≤ w₂ + v₂)
   (hbrp : ∀ x ∈ b_rem,0 < x) (hcrp : ∀ y ∈ c_rem,0 < y)
   (hbs:1+w₂ + b_rem.sum=d) (hcs:v₁ + v₂ + c_rem.sum=d)
   (hfd:b_rem.card+c_rem.card+3≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem) :
   _B d (1::ₘw₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) 1 v₁ w₂ v₂ := by
 have hcard_pos:1≤ b_rem.card+c_rem.card:=by
   rcases h1 with h1b | h1c
   · have:=card_pos.mpr (_S h1b);omega
   · have:=card_pos.mpr (_S h1c);omega
 have hsub:_I (d - 1) (w₂ ::ₘ b_rem) (v₂ ::ₘ (v₁ - 1)::ₘc_rem) w₂ v₂ :=
   _ah (d - 1) (by simp;omega) hw₂ hv₂ hwv2
     hbrp (fun y hy => (mem_cons.mp hy).elim (fun h => by omega) (hcrp y))
     (by omega) (by simp;omega) (by simp;omega)
     (h1.elim Or.inl (fun h => Or.inr (mem_cons_of_mem h)))
 exact _ca hv₁ hw₂ hv₂ hfd hsub

private lemma _cn {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw1_2:2≤ w₁) (hv1_2:2≤ v₁) (hw2_2:2≤ w₂) (hv2_2:2≤ v₂)
   (hnot2222 : ¬ (w₁ = 2∧v₁ = 2∧w₂ = 2∧v₂ = 2))
   (hbrp : ∀ x ∈ b_rem,0 < x) (hcrp : ∀ y ∈ c_rem,0 < y)
   (hbs:w₁ + w₂ + b_rem.sum=d) (hcs:v₁ + v₂ + c_rem.sum=d)
   (hdf:d=b_rem.card+c_rem.card+3) (h1:1 ∈ b_rem∨1 ∈ c_rem)
   (ih : ∀ {w₁' v₁' w₂' v₂' : ℕ} {b' c':Multiset ℕ},
     1≤ w₁'→ 1≤ v₁'→ 1≤ w₂'→ 1≤ v₂' →
     3≤ w₁'+v₁'→ 3≤ w₂'+v₂' →
     (∀ x ∈ b',0 < x)→ (∀ y ∈ c',0 < y) →
     w₁'+w₂'+b'.sum=d - 1→ v₁'+v₂'+c'.sum=d - 1 →
     b'.card+c'.card+3≤ d - 1→ (1 ∈ b'∨1 ∈ c') →
     _B (d - 1) (w₁'::ₘw₂'::ₘb') (v₁'::ₘv₂'::ₘc') w₁' v₁' w₂' v₂') :
   _B d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ := by
 have h9:9≤ w₁ + v₁ + w₂ + v₂ := by
   by_contra hlt
   exact hnot2222 ⟨by omega,by omega,by omega,by omega⟩
 have hcnt1_ge:2≤ b_rem.count 1+c_rem.count 1:=by
   have hb_ge:=_aE b_rem hbrp;have hc_ge:=_aE c_rem hcrp;omega
 by_cases hc1:1 ∈ c_rem
 · let c_rem':=c_rem.erase 1;have hc_eq:1::ₘc_rem'=c_rem:=cons_erase hc1
   have hc_card:c_rem'.card+1=c_rem.card:=by
     have:=congrArg Multiset.card hc_eq;simp at this;omega
   have hc_sum:c_rem'.sum+1=c_rem.sum:=by
     have:=congrArg Multiset.sum hc_eq;simp at this;omega
   have hc_pos' : ∀ y ∈ c_rem',0 < y:=fun y hy => hcrp y (mem_of_mem_erase hy)
   have h1':1 ∈ b_rem∨1 ∈ c_rem':=by
     have hcnt:c_rem'.count 1=c_rem.count 1 - 1:=by simp [c_rem']
     by_cases hcb:0 < b_rem.count 1
     · exact Or.inl (count_pos.mp hcb)
     · exact Or.inr (count_pos.mp (by omega))
   have hsub:=ih (w₁':=w₁ - 1) (v₁':=v₁) (w₂':=w₂) (v₂':=v₂)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hbrp hc_pos'
     (by omega) (by omega) (by omega) h1'
   have hlift:=_bf hw1_2 (by omega) hsub
   rwa [hc_eq] at hlift
 · have hb1:1 ∈ b_rem:=h1.resolve_right hc1;have hcc0:c_rem.count 1=0:=count_eq_zero.mpr hc1;let b_rem':=b_rem.erase 1;have hb_eq:1::ₘb_rem'=b_rem:=cons_erase hb1
   have hb_card:b_rem'.card+1=b_rem.card:=by
     have:=congrArg Multiset.card hb_eq;simp at this;omega
   have hb_sum:b_rem'.sum+1=b_rem.sum:=by
     have:=congrArg Multiset.sum hb_eq;simp at this;omega
   have hb_pos' : ∀ x ∈ b_rem',0 < x:=fun x hx => hbrp x (mem_of_mem_erase hx)
   have h1':1 ∈ c_rem∨1 ∈ b_rem':=by
     have hcnt:b_rem'.count 1=b_rem.count 1 - 1:=by simp [b_rem']
     exact Or.inr (count_pos.mp (by omega))
   have hsub:=ih (w₁':=v₁ - 1) (v₁':=w₁) (w₂':=v₂) (v₂':=w₂)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcrp hb_pos'
     (by omega) (by omega) (by omega) h1'
   have hlift:=_bf hv1_2 (by omega) hsub
   rw [hb_eq] at hlift;exact _aJ hlift

private lemma _aX :
   ∀ (d : ℕ) {w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem:Multiset ℕ},
   1≤ w₁ → 1≤ v₁ → 1≤ w₂ → 1≤ v₂ →
   3≤ w₁ + v₁ → 3≤ w₂ + v₂ →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c_rem,0 < y) →
   w₁ + w₂ + b_rem.sum=d→ v₁ + v₂ + c_rem.sum=d →
   b_rem.card+c_rem.card+3≤ d →
   (1 ∈ b_rem∨1 ∈ c_rem) →
   _B d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ := by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro w₁ v₁ w₂ v₂ b_rem c_rem hw1 hv1 hw2 hv2 hwv1 hwv2 hbrp hcrp hbs hcs hfd h1
   by_cases hw1_1:w₁ = 1
   · subst hw1_1
     exact _aM (by omega) hw2 hv2 hwv2 hbrp hcrp hbs hcs hfd h1
   by_cases hv1_1:v₁ = 1
   · subst hv1_1
     exact _aJ (_aM (v₁ := w₁) (by omega) hv2 hw2 (by omega)
       hcrp hbrp hcs hbs (by omega) h1.symm)
   by_cases hw2_1:w₂ = 1
   · subst hw2_1
     have hres:=_av
       (_aM (v₁ := v₂) (by omega) hw1 hv1 hwv1 hbrp hcrp (by omega) (by omega)
         hfd h1)
     rwa [cons_swap 1 w₁,cons_swap v₂ v₁] at hres
   by_cases hv2_1:v₂ = 1
   · subst hv2_1
     have hres:=_av (_aJ
       (_aM (d:=d) (v₁ := w₂) (by omega) hv1 hw1 (by omega) hcrp hbrp
         (by omega) (by omega) (by omega) h1.symm))
     rwa [cons_swap w₂ w₁,cons_swap 1 v₁] at hres
   by_cases h2222:w₁ = 2∧v₁ = 2∧w₂ = 2∧v₂ = 2
   · rcases h2222 with ⟨rfl,rfl,rfl,rfl⟩;exact _cx hbrp hcrp hbs hcs hfd h1
   by_cases hgt:b_rem.card+c_rem.card+3 < d
   · by_cases hsum1:5≤ w₁ + v₁
     · have hsub:=ih (d - 1) (by omega) (w₁ := w₁ - 1) (v₁ := v₁ - 1) (w₂ := w₂) (v₂ := v₂)
         (by omega) (by omega) hw2 hv2 (by omega) hwv2 hbrp hcrp
         (by omega) (by omega) (by omega) h1
       have hlift:=_be (by omega) hsub
       have hres:=_ai (show d - 1+1=d by omega) hlift
       simpa [show w₁ - 1+1=w₁ by omega,show v₁ - 1+1=v₁ by omega] using hres
     · have hsub:=ih (d - 1) (by omega) (w₁ := w₂ - 1) (v₁ := v₂ - 1) (w₂ := w₁) (v₂ := v₁)
         (by omega) (by omega) hw1 hv1 (by omega) hwv1 hbrp hcrp
         (by omega) (by omega) (by omega) h1
       have hlift:=_be (by omega) hsub
       have hres:=_av
         (_ai (show d - 1+1=d by omega) hlift)
       rw [cons_swap (w₂ - 1+1) w₁,cons_swap (v₂ - 1+1) v₁] at hres
       simpa [show w₂ - 1+1=w₂ by omega,show v₂ - 1+1=v₂ by omega] using hres
   · exact _cn (by omega) (by omega) (by omega) (by omega) h2222
       hbrp hcrp hbs hcs (by omega) h1 (ih (d - 1) (by omega))

private lemma _b5 {d : ℕ} (p:Perm (Fin d))
   {e₁ e₂ : Fin d} (he12:e₁ ≠ e₂)
   {k₁ k₂ k₃ k₄ : Fin 4}
   (hk12:k₁ ≠ k₂) (hk13:k₁ ≠ k₃) (hk14:k₁ ≠ k₄)
   (hk23:k₂ ≠ k₃) (hk24:k₂ ≠ k₄) (hk34:k₃ ≠ k₄) :
   let ι : Fin d ↪ Fin (d+4) :=
     ⟨fun i => finSumFinEquiv (Sum.inl i),fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
   let b₁ : Fin (d+4):=finSumFinEquiv (Sum.inr k₁);let b₂ : Fin (d+4):=finSumFinEquiv (Sum.inr k₂);let b₃ : Fin (d+4):=finSumFinEquiv (Sum.inr k₃);let b₄ : Fin (d+4):=finSumFinEquiv (Sum.inr k₄)
   let p':Perm (Fin (d+4)) :=
     _d p (1:Perm (Fin 4)) * swap (ι e₁) b₁ * swap (ι e₁) b₂ *
       swap (ι e₂) b₃ * swap (ι e₂) b₄
   (p' (ι e₁)=b₂ ∧ p' b₂ = b₁ ∧ p' b₁ = ι (p e₁) ∧
    p' (ι e₂)=b₄ ∧ p' b₄ = b₃ ∧ p' b₃ = ι (p e₂) ∧
    (∀ v:Fin d,v≠ e₁ → v≠ e₂ → p' (ι v) = ι (p v))) ∧
   (¬ p.SameCycle e₁ e₂ →
     fullCycleType p'+{oL p e₁,oL p e₂}=fullCycleType p+{oL p e₁ + 2,oL p e₂ + 2} ∧
     oL p' (ι e₁)=oL p e₁ + 2∧oL p' (ι e₂)=oL p e₂ + 2 ∧
     ¬ p'.SameCycle (ι e₁) (ι e₂)) ∧
   (p.SameCycle e₁ e₂ →
     fullCycleType p'+{oL p e₁}=fullCycleType p+{oL p e₁ + 4} ∧
     oL p' (ι e₁)=oL p e₁ + 4∧p'.SameCycle (ι e₁) (ι e₂)):=by
 intro ι b₁ b₂ b₃ b₄ p';let p₀ : Perm (Fin (d+4)):=_d p (1:Perm (Fin 4));let p₁ : Perm (Fin (d+4)):=p₀ * swap (ι e₁) b₁;let p₂ : Perm (Fin (d+4)):=p₁ * swap (ι e₁) b₂;let p₃ : Perm (Fin (d+4)):=p₂ * swap (ι e₂) b₃;have hp'_eq:p'=p₃ * swap (ι e₂) b₄ := rfl
 have hne_lr : ∀ (v:Fin d) (k:Fin 4),ι v≠ finSumFinEquiv (Sum.inr k) :=
   fun v k h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
 have hne_e : ι e₁ ≠ ι e₂ := fun h => he12 (ι.injective h);have hb12:b₁ ≠ b₂ := fun h => hk12 (Sum.inr.inj (finSumFinEquiv.injective h));have hb13:b₁ ≠ b₃ := fun h => hk13 (Sum.inr.inj (finSumFinEquiv.injective h));have hb14:b₁ ≠ b₄ := fun h => hk14 (Sum.inr.inj (finSumFinEquiv.injective h));have hb23:b₂ ≠ b₃ := fun h => hk23 (Sum.inr.inj (finSumFinEquiv.injective h));have hb24:b₂ ≠ b₄ := fun h => hk24 (Sum.inr.inj (finSumFinEquiv.injective h));have hb34:b₃ ≠ b₄ := fun h => hk34 (Sum.inr.inj (finSumFinEquiv.injective h));have hp0_inl : ∀ v:Fin d,p₀ (ι v) = ι (p v):=fun v => _aA p 1 v
 have hp0_inr : ∀ k:Fin 4,p₀ (finSumFinEquiv (Sum.inr k))=finSumFinEquiv (Sum.inr k) :=
   fun k => by simpa using _al p (1:Perm (Fin 4)) k
 have hval:p' (ι e₁)=b₂ ∧ p' b₂ = b₁ ∧ p' b₁ = ι (p e₁) ∧
     p' (ι e₂)=b₄ ∧ p' b₄ = b₃ ∧ p' b₃ = ι (p e₂) ∧
     (∀ v:Fin d,v≠ e₁ → v≠ e₂ → p' (ι v) = ι (p v)):=by
   refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   · simp only [p',Perm.mul_apply]
     rw [swap_apply_of_ne_of_ne hne_e (hne_lr e₁ k₄),
       swap_apply_of_ne_of_ne hne_e (hne_lr e₁ k₃),
       swap_apply_left,
       swap_apply_of_ne_of_ne (hne_lr e₁ k₂).symm hb12.symm]
     exact hp0_inr k₂
   · simp only [p',Perm.mul_apply]
     rw [swap_apply_of_ne_of_ne (hne_lr e₂ k₂).symm hb24,
       swap_apply_of_ne_of_ne (hne_lr e₂ k₂).symm hb23,
       swap_apply_right,swap_apply_left]
     exact hp0_inr k₁
   · simp only [p',Perm.mul_apply]
     rw [swap_apply_of_ne_of_ne (hne_lr e₂ k₁).symm hb14,
       swap_apply_of_ne_of_ne (hne_lr e₂ k₁).symm hb13,
       swap_apply_of_ne_of_ne (hne_lr e₁ k₁).symm hb12,
       swap_apply_right]
     exact hp0_inl e₁
   · simp only [p',Perm.mul_apply]
     rw [swap_apply_left,
       swap_apply_of_ne_of_ne (hne_lr e₂ k₄).symm hb34.symm,
       swap_apply_of_ne_of_ne (hne_lr e₁ k₄).symm hb24.symm,
       swap_apply_of_ne_of_ne (hne_lr e₁ k₄).symm hb14.symm]
     exact hp0_inr k₄
   · simp only [p',Perm.mul_apply]
     rw [swap_apply_right,swap_apply_left,
       swap_apply_of_ne_of_ne (hne_lr e₁ k₃).symm hb23.symm,
       swap_apply_of_ne_of_ne (hne_lr e₁ k₃).symm hb13.symm]
     exact hp0_inr k₃
   · simp only [p',Perm.mul_apply]
     rw [swap_apply_of_ne_of_ne (hne_lr e₂ k₃).symm hb34,
       swap_apply_right,
       swap_apply_of_ne_of_ne hne_e.symm (hne_lr e₂ k₂),
       swap_apply_of_ne_of_ne hne_e.symm (hne_lr e₂ k₁)]
     exact hp0_inl e₂
   · intro v hv1 hv2;have h1 : ι v≠ ι e₁ := fun h => hv1 (ι.injective h);have h2 : ι v≠ ι e₂ := fun h => hv2 (ι.injective h);simp only [p',Perm.mul_apply]
     rw [swap_apply_of_ne_of_ne h2 (hne_lr v k₄),
       swap_apply_of_ne_of_ne h2 (hne_lr v k₃),
       swap_apply_of_ne_of_ne h1 (hne_lr v k₂),
       swap_apply_of_ne_of_ne h1 (hne_lr v k₁)]
     exact hp0_inl v
 have h1_4:fullCycleType (1:Perm (Fin 4))={1,1,1,1}:=by
   have hoL : ∀ i:Fin 4,oL (1:Perm (Fin 4)) i=1 :=
     fun i => (_u (1:Perm (Fin 4)) i).mpr rfl
   have h:=_af (d:=4) (k:=1) (c:=4)
     (p:=(1:Perm (Fin 4))) (by omega) (by omega) hoL
   simpa [replicate_succ] using h
 have hf0:fullCycleType p₀ = fullCycleType p+{1,1,1,1}:=by
   rw [show p₀ = _d p 1 from rfl,_n,h1_4]
 have hoL0_inl : ∀ v:Fin d,oL p₀ (ι v)=oL p v:=fun v => _Q p 1 v
 have hoL0_inr : ∀ k:Fin 4,oL p₀ (finSumFinEquiv (Sum.inr k))=1:=fun k => by
   rw [show p₀ = _d p 1 from rfl,_a0,(_u (1:Perm (Fin 4)) k).mpr rfl]
 have hns0_lr : ∀ (v:Fin d) (k:Fin 4),¬ p₀.SameCycle (ι v) (finSumFinEquiv (Sum.inr k)) :=
   fun v k => _l p 1 v k
 have hns0_rr : ∀ (k k':Fin 4),k≠ k' →
     ¬ p₀.SameCycle (finSumFinEquiv (Sum.inr k)) (finSumFinEquiv (Sum.inr k')):=fun k k' hkk' => by
   rw [_c0 (hp0_inr k)];exact fun h => hkk' (Sum.inr.inj (finSumFinEquiv.injective h))

 have hns1 : ¬ p₀.SameCycle (ι e₁) b₁ := hns0_lr e₁ k₁
 have hf1:fullCycleType p₁ + {oL p e₁,1}=fullCycleType p₀ + {oL p e₁ + 1}:=by
   have h:=_m p₀ hns1
   rwa [hoL0_inl e₁,hoL0_inr k₁] at h
 have hoL1_e1:oL p₁ (ι e₁)=oL p e₁ + 1:=by
   rw [_M p₀ hns1,hoL0_inl e₁,hoL0_inr k₁]
 have hns1_e1_b2 : ¬ p₁.SameCycle (ι e₁) b₂ := by
   intro h;rcases (_f p₀ hns1 b₂).mp h with h1 | h2
   · exact hns0_lr e₁ k₂ h1
   · exact hns0_rr k₁ k₂ hk12 h2
 have hoL1_inr : ∀ k:Fin 4,k≠ k₁ →
     oL p₁ (finSumFinEquiv (Sum.inr k))=1 ∧
     (∀ w,p₁.SameCycle (finSumFinEquiv (Sum.inr k)) w↔p₀.SameCycle (finSumFinEquiv (Sum.inr k)) w):=by
   intro k hk;have ha : ¬ p₀.SameCycle (ι e₁) (finSumFinEquiv (Sum.inr k)):=hns0_lr e₁ k;have hb : ¬ p₀.SameCycle b₁ (finSumFinEquiv (Sum.inr k)):=hns0_rr k₁ k hk.symm
   exact ⟨by rw [_K p₀ ha hb,hoL0_inr k],
     fun w => _X p₀ ha hb⟩

 have hf2:fullCycleType p₂ + {oL p e₁ + 1,1}=fullCycleType p₁ + {oL p e₁ + 2}:=by
   have h:=_m p₁ hns1_e1_b2;rw [hoL1_e1,(hoL1_inr k₂ hk12.symm).1] at h
   simpa [show oL p e₁ + 1+1=oL p e₁ + 2 by omega] using h
 have hoL2_e1:oL p₂ (ι e₁)=oL p e₁ + 2:=by
   rw [_M p₁ hns1_e1_b2,hoL1_e1,(hoL1_inr k₂ hk12.symm).1]
 have hoL2_inr : ∀ k:Fin 4,k≠ k₁ → k≠ k₂ →
     oL p₂ (finSumFinEquiv (Sum.inr k))=1 ∧
     (∀ w,p₂.SameCycle (finSumFinEquiv (Sum.inr k)) w↔p₀.SameCycle (finSumFinEquiv (Sum.inr k)) w):=by
   intro k hk1 hk2;have h1:=hoL1_inr k hk1
   have ha : ¬ p₁.SameCycle (ι e₁) (finSumFinEquiv (Sum.inr k)):=fun h => by
     have:=(h1.2 (ι e₁)).mp h.symm;exact hns0_lr e₁ k this.symm
   have hb : ¬ p₁.SameCycle b₂ (finSumFinEquiv (Sum.inr k)):=fun h => by
     have:=(h1.2 b₂).mp h.symm;exact hns0_rr k₂ k hk2.symm this.symm
   exact ⟨by rw [_K p₁ ha hb,h1.1],
     fun w => (_X p₁ ha hb).trans (h1.2 w)⟩
 have hns2_e2_b3 : ¬ p₂.SameCycle (ι e₂) b₃ := fun h => by
   have:=((hoL2_inr k₃ hk13.symm hk23.symm).2 (ι e₂)).mp h.symm;exact hns0_lr e₂ k₃ this.symm

 have hf3:fullCycleType p₃ + {oL p₂ (ι e₂),1}=fullCycleType p₂ + {oL p₂ (ι e₂)+1}:=by
   have h:=_m p₂ hns2_e2_b3
   rwa [(hoL2_inr k₃ hk13.symm hk23.symm).1] at h
 have hoL3_e2:oL p₃ (ι e₂)=oL p₂ (ι e₂)+1:=by
   rw [_M p₂ hns2_e2_b3,(hoL2_inr k₃ hk13.symm hk23.symm).1]
 have hoL3_b4:oL p₃ b₄ = 1∧(∀ w,p₃.SameCycle b₄ w↔p₀.SameCycle b₄ w):=by
   have h2:=hoL2_inr k₄ hk14.symm hk24.symm
   have ha : ¬ p₂.SameCycle (ι e₂) b₄ := fun h => by
     have:=(h2.2 (ι e₂)).mp h.symm;exact hns0_lr e₂ k₄ this.symm
   have hb : ¬ p₂.SameCycle b₃ b₄ := fun h => by
     have:=(h2.2 b₃).mp h.symm;exact hns0_rr k₃ k₄ hk34 this.symm
   exact ⟨by rw [_K p₂ ha hb,h2.1],
     fun w => (_X p₂ ha hb).trans (h2.2 w)⟩
 have hns3_e2_b4 : ¬ p₃.SameCycle (ι e₂) b₄ := fun h => by
   have:=(hoL3_b4.2 (ι e₂)).mp h.symm;exact hns0_lr e₂ k₄ this.symm

 have hf4:fullCycleType p'+{oL p₂ (ι e₂)+1,1}=fullCycleType p₃ + {oL p₂ (ι e₂)+2}:=by
   have h:=_m p₃ hns3_e2_b4;rw [hoL3_e2,hoL3_b4.1] at h
   simpa [hp'_eq,show oL p₂ (ι e₂)+1+1=oL p₂ (ι e₂)+2 by omega] using h
 have hoL4_e2:oL p' (ι e₂)=oL p₂ (ι e₂)+2:=by
   rw [hp'_eq,_M p₃ hns3_e2_b4,hoL3_e2,hoL3_b4.1]

 have hf_comb:fullCycleType p'+{oL p e₁}+{oL p₂ (ι e₂)} =
     fullCycleType p+{oL p e₁ + 2}+{oL p₂ (ι e₂)+2}:=by
   have hsum :
       (fullCycleType p'+{oL p e₁}+{oL p₂ (ι e₂)}) +
         ({oL p₂ (ι e₂)+1}+{oL p e₁ + 1}+{1,1,1,1}) =
       (fullCycleType p+{oL p e₁ + 2}+{oL p₂ (ι e₂)+2}) +
         ({oL p₂ (ι e₂)+1}+{oL p e₁ + 1}+{1,1,1,1}):=by
     have hp_pair : ∀ a b : ℕ,({a,b}:Multiset ℕ)={a}+{b}:=fun _ _ => rfl;have h4_eq:({1,1,1,1}:Multiset ℕ)={1}+{1}+{1}+{1}:=rfl;rw [hp_pair] at hf1 hf2 hf3 hf4;rw [h4_eq] at hf0 ⊢
     calc (fullCycleType p'+{oL p e₁}+{oL p₂ (ι e₂)}) +
             ({oL p₂ (ι e₂)+1}+{oL p e₁ + 1}+({1}+{1}+{1}+{1}))
         = (fullCycleType p'+({oL p₂ (ι e₂)+1}+{1}))+{oL p e₁}+{oL p₂ (ι e₂)} +
             {oL p e₁ + 1}+({1}+{1}+{1}):=by abel
       _=(fullCycleType p₃ + {oL p₂ (ι e₂)+2})+{oL p e₁}+{oL p₂ (ι e₂)} +
             {oL p e₁ + 1}+({1}+{1}+{1}):=by rw [hf4]
       _=(fullCycleType p₃ + ({oL p₂ (ι e₂)}+{1}))+{oL p₂ (ι e₂)+2}+{oL p e₁} +
             {oL p e₁ + 1}+({1}+{1}):=by abel
       _=(fullCycleType p₂ + {oL p₂ (ι e₂)+1})+{oL p₂ (ι e₂)+2}+{oL p e₁} +
             {oL p e₁ + 1}+({1}+{1}):=by rw [hf3]
       _=(fullCycleType p₂ + ({oL p e₁ + 1}+{1}))+{oL p₂ (ι e₂)+1} +
             {oL p₂ (ι e₂)+2}+{oL p e₁}+{1}:=by abel
       _=(fullCycleType p₁ + {oL p e₁ + 2})+{oL p₂ (ι e₂)+1} +
             {oL p₂ (ι e₂)+2}+{oL p e₁}+{1}:=by rw [hf2]
       _=(fullCycleType p₁ + ({oL p e₁}+{1}))+{oL p e₁ + 2}+{oL p₂ (ι e₂)+1} +
             {oL p₂ (ι e₂)+2}:=by abel
       _=(fullCycleType p₀ + {oL p e₁ + 1})+{oL p e₁ + 2}+{oL p₂ (ι e₂)+1} +
             {oL p₂ (ι e₂)+2}:=by rw [hf1]
       _=(fullCycleType p+({1}+{1}+{1}+{1})+{oL p e₁ + 1})+{oL p e₁ + 2} +
             {oL p₂ (ι e₂)+1}+{oL p₂ (ι e₂)+2}:=by rw [hf0]
       _=(fullCycleType p+{oL p e₁ + 2}+{oL p₂ (ι e₂)+2}) +
             ({oL p₂ (ι e₂)+1}+{oL p e₁ + 1}+({1}+{1}+{1}+{1})):=by abel
   exact add_right_cancel hsum
 refine ⟨hval,?_,?_⟩
 ·
   intro hdiff
   have hns0_12 : ¬ p₀.SameCycle (ι e₁) (ι e₂):=fun h =>
     hdiff ((_O p 1 e₁ e₂).mp h)
   have hns0_b1_e2 : ¬ p₀.SameCycle b₁ (ι e₂):=fun h => hns0_lr e₂ k₁ h.symm
   have hns1_12 : ¬ p₁.SameCycle (ι e₁) (ι e₂):=by
     intro h;rcases (_f p₀ hns1 (ι e₂)).mp h with h1 | h2
     · exact hns0_12 h1
     · exact hns0_b1_e2 h2
   have hns1_b2_e2 : ¬ p₁.SameCycle b₂ (ι e₂):=fun h => by
     have:=((hoL1_inr k₂ hk12.symm).2 (ι e₂)).mp h;exact hns0_lr e₂ k₂ this.symm
   have hoL1_e2:oL p₁ (ι e₂)=oL p e₂ := by
     rw [_K p₀ hns0_12 hns0_b1_e2,hoL0_inl e₂]
   have hoL2_e2:oL p₂ (ι e₂)=oL p e₂ := by
     rw [_K p₁ hns1_12 hns1_b2_e2,hoL1_e2]
   have hns2_12 : ¬ p₂.SameCycle (ι e₁) (ι e₂):=by
     intro h;rcases (_f p₁ hns1_e1_b2 (ι e₂)).mp h with h1 | h2
     · exact hns1_12 h1
     · exact hns1_b2_e2 h2
   have hns2_b3_e1 : ¬ p₂.SameCycle b₃ (ι e₁):=fun h => by
     have:=((hoL2_inr k₃ hk13.symm hk23.symm).2 (ι e₁)).mp h;exact hns0_lr e₁ k₃ this.symm
   have hns3_21 : ¬ p₃.SameCycle (ι e₂) (ι e₁):=by
     intro h;rcases (_f p₂ hns2_e2_b3 (ι e₁)).mp h with h1 | h2
     · exact hns2_12 h1.symm
     · exact hns2_b3_e1 h2
   have hns3_b4_e1 : ¬ p₃.SameCycle b₄ (ι e₁):=fun h => by
     have:=(hoL3_b4.2 (ι e₁)).mp h;exact hns0_lr e₁ k₄ this.symm
   have hoL3_e1:oL p₃ (ι e₁)=oL p e₁ + 2:=by
     rw [_K p₂ (fun h => hns2_12 h.symm) hns2_b3_e1,hoL2_e1]
   have hoL4_e1:oL p' (ι e₁)=oL p e₁ + 2:=by
     rw [hp'_eq,_K p₃ hns3_21 hns3_b4_e1,hoL3_e1]
   have hns4_12 : ¬ p'.SameCycle (ι e₁) (ι e₂):=by
     intro h;rcases (_f p₃ hns3_e2_b4 (ι e₁)).mp h.symm with h1 | h2
     · exact hns3_21 h1
     · exact hns3_b4_e1 h2
   rw [hoL2_e2] at hf_comb hoL4_e2;refine ⟨?_,hoL4_e1,hoL4_e2,hns4_12⟩;simpa only [_o,add_assoc] using hf_comb
 ·
   intro hsame;have hsc0:p₀.SameCycle (ι e₁) (ι e₂):=(_O p 1 e₁ e₂).mpr hsame
   have hsc1:p₁.SameCycle (ι e₁) (ι e₂) :=
     (_f p₀ hns1 (ι e₂)).mpr (Or.inl hsc0)
   have hsc2:p₂.SameCycle (ι e₁) (ι e₂) :=
     (_f p₁ hns1_e1_b2 (ι e₂)).mpr (Or.inl hsc1)
   have hoL2_e2:oL p₂ (ι e₂)=oL p e₁ + 2:=by
     rw [← _b hsc2,hoL2_e1]
   have hsc3:p₃.SameCycle (ι e₂) (ι e₁) :=
     (_f p₂ hns2_e2_b3 (ι e₁)).mpr (Or.inl hsc2.symm)
   have hsc4:p'.SameCycle (ι e₂) (ι e₁) :=
     (_f p₃ hns3_e2_b4 (ι e₁)).mpr (Or.inl hsc3)
   rw [hoL2_e2] at hf_comb hoL4_e2
   have hcancel:fullCycleType p'+{oL p e₁}=fullCycleType p+{oL p e₁ + 4}:=by
     have h1:(fullCycleType p'+{oL p e₁})+{oL p e₁ + 2} =
         (fullCycleType p+{oL p e₁ + 4})+{oL p e₁ + 2}:=by
       rw [hf_comb,show oL p e₁ + 2+2=oL p e₁ + 4 by omega];abel
     exact add_right_cancel h1
   refine ⟨hcancel,?_,hsc4.symm⟩;rw [_b hsc4.symm,hoL4_e2]

private lemma _bt {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
   Transitive x y z ↔
     ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,z}:Set (Perm (Fin d))),g i=j:=by
 have hy:y=x⁻¹ * z⁻¹ := by
   calc y=x⁻¹ * (x * y * z) * z⁻¹ := by group
     _=x⁻¹ * 1 * z⁻¹ := by rw [hxyz]
     _=x⁻¹ * z⁻¹ := by group
 have heq:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({x,z}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl | rfl
     · exact subset_closure (by simp)
     · rw [hy]
       exact Subgroup.mul_mem _
         (Subgroup.inv_mem _ (subset_closure (by simp)))
         (Subgroup.inv_mem _ (subset_closure (by simp)))
     · exact subset_closure (by simp)
   · apply Subgroup.closure_mono;intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs ⊢
     rcases hs with rfl | rfl <;> simp
 constructor <;> intro h i j <;> rcases h i j with ⟨g,hg,hij⟩
 · exact ⟨g,heq ▸ hg,hij⟩
 · exact ⟨g,heq.symm ▸ hg,hij⟩

private lemma _br {d : ℕ} {x y z:Perm (Fin d)}
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   {p₁ p₃ : Fin d} (hp13:p₁ ≠ p₃) :
   ∃ (x' y' z':Perm (Fin (d+4))) (ι : Fin d ↪ Fin (d+4)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=2::ₘ2::ₘfullCycleType x ∧
     (¬ y.SameCycle p₁ p₃ →
       fullCycleType y'+{oL y p₁,oL y p₃}=fullCycleType y+{oL y p₁ + 2,oL y p₃ + 2} ∧
       oL y' (ι p₁)=oL y p₁ + 2∧oL y' (ι p₃)=oL y p₃ + 2 ∧
       ¬ y'.SameCycle (ι p₁) (ι p₃)) ∧
     (y.SameCycle p₁ p₃ →
       fullCycleType y'+{oL y p₁}=fullCycleType y+{oL y p₁ + 4} ∧
       oL y' (ι p₁)=oL y p₁ + 4∧y'.SameCycle (ι p₁) (ι p₃)) ∧
     (¬ z.SameCycle p₁ p₃ →
       fullCycleType z'+{oL z p₁,oL z p₃}=fullCycleType z+{oL z p₁ + 2,oL z p₃ + 2} ∧
       oL z' (ι p₁)=oL z p₁ + 2∧oL z' (ι p₃)=oL z p₃ + 2 ∧
       ¬ z'.SameCycle (ι p₁) (ι p₃)) ∧
     (z.SameCycle p₁ p₃ →
       fullCycleType z'+{oL z p₁}=fullCycleType z+{oL z p₁ + 4} ∧
       oL z' (ι p₁)=oL z p₁ + 4∧z'.SameCycle (ι p₁) (ι p₃)):=by
 let u₁ : Fin d:=z⁻¹ p₁;let u₃ : Fin d:=z⁻¹ p₃;have hu13:u₁ ≠ u₃ := fun h => hp13 (z⁻¹.injective h);have hzu1:z u₁ = p₁ := _w z p₁;have hzu3:z u₃ = p₃ := _w z p₃
 let ι : Fin d ↪ Fin (d+4) :=
   ⟨fun i => finSumFinEquiv (Sum.inl i),fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
 let a₀ : Fin (d+4):=finSumFinEquiv (Sum.inr (0:Fin 4));let a₁ : Fin (d+4):=finSumFinEquiv (Sum.inr (1:Fin 4));let a₂ : Fin (d+4):=finSumFinEquiv (Sum.inr (2:Fin 4));let a₃ : Fin (d+4):=finSumFinEquiv (Sum.inr (3:Fin 4));let x₂ : Perm (Fin 4):=swap (0:Fin 4) 2 * swap 1 3;let x':Perm (Fin (d+4)):=_d x x₂
 let y':Perm (Fin (d+4)) :=
   _d y (1:Perm (Fin 4)) * swap (ι p₁) a₁ * swap (ι p₁) a₂ *
     swap (ι p₃) a₃ * swap (ι p₃) a₀
 let z':Perm (Fin (d+4)) :=
   _d z (1:Perm (Fin 4)) * swap (ι u₁) a₀ * swap (ι u₁) a₁ *
     swap (ι u₃) a₂ * swap (ι u₃) a₃
 have hy_props:=_b5 y hp13 (k₁ := 1) (k₂ := 2) (k₃ := 3) (k₄ := 0)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
 have hz_props:=_b5 z hu13 (k₁ := 0) (k₂ := 1) (k₃ := 2) (k₄ := 3)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
 rcases hy_props with ⟨⟨hyp1,hya2,hya1,hyp3,hya0,hya3,hy_oth⟩,hy_diff,hy_same⟩;rcases hz_props with ⟨⟨hzu1',hza1,hza0,hzu3',hza3,hza2,hz_oth⟩,hz_diff,hz_same⟩;have hx_inl : ∀ v:Fin d,x' (ι v) = ι (x v):=fun v => _aA x x₂ v
 have hx_a0:x' a₀ = a₂ := by
   change _d x x₂ (finSumFinEquiv (Sum.inr 0))=finSumFinEquiv (Sum.inr 2);rw [_al];congr 2
 have hx_a1:x' a₁ = a₃ := by
   change _d x x₂ (finSumFinEquiv (Sum.inr 1))=finSumFinEquiv (Sum.inr 3);rw [_al];congr 2
 have hx_a2:x' a₂ = a₀ := by
   change _d x x₂ (finSumFinEquiv (Sum.inr 2))=finSumFinEquiv (Sum.inr 0);rw [_al];congr 2
 have hx_a3:x' a₃ = a₁ := by
   change _d x x₂ (finSumFinEquiv (Sum.inr 3))=finSumFinEquiv (Sum.inr 1);rw [_al];congr 2
 have hxyz_app : ∀ v:Fin d,x (y (z v))=v:=fun v => by
   have h:=congrArg (fun p:Perm (Fin d) => p v) hxyz;simpa [Perm.mul_apply] using h
 have hxyz':x' * y' * z'=1:=by
   apply Equiv.ext;intro w;obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective w;simp only [Perm.mul_apply,Perm.one_apply]
   cases sw with
   | inl v =>
     change x' (y' (z' (ι v))) = ι v
     by_cases hv1:v=u₁
     · subst hv1;rw [hzu1',hya1,hx_inl,← hzu1,hxyz_app u₁]
     · by_cases hv3:v=u₃
       · subst hv3;rw [hzu3',hya3,hx_inl,← hzu3,hxyz_app u₃]
       · have hzv1:z v≠ p₁ := fun h => hv1 (z.injective (h.trans hzu1.symm));have hzv3:z v≠ p₃ := fun h => hv3 (z.injective (h.trans hzu3.symm));rw [hz_oth v hv1 hv3,hy_oth (z v) hzv1 hzv3,hx_inl,hxyz_app v]
   | inr k =>
     fin_cases k
     · change x' (y' (z' a₀))=a₀;rw [hza0,hzu1,hyp1,hx_a2]
     · change x' (y' (z' a₁))=a₁;rw [hza1,hya0,hx_a3]
     · change x' (y' (z' a₂))=a₂;rw [hza2,hzu3,hyp3,hx_a0]
     · change x' (y' (z' a₃))=a₃;rw [hza3,hya2,hx_a1]
 have hfx2:fullCycleType x₂ = {2,2}:=by
   have h:=_t x₂ [[0,2],[1,3]] (by decide)
     (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hfx':fullCycleType x'=2::ₘ2::ₘfullCycleType x:=by
   rw [show x'=_d x x₂ from rfl,_n,hfx2];simp only [_o,← singleton_add];abel
 have hz'3_1:(z' ^ 3) (ι u₁) = ι (z u₁):=by
   rw [pow_succ,pow_succ,pow_one,Perm.mul_apply,Perm.mul_apply,hzu1',hza1,hza0]
 have hz'3_3:(z' ^ 3) (ι u₃) = ι (z u₃):=by
   rw [pow_succ,pow_succ,pow_one,Perm.mul_apply,Perm.mul_apply,hzu3',hza3,hza2]
 have htr':Transitive x' y' z':=by
   rw [_bt hxyz'];let G:=Subgroup.closure ({x',z'}:Set (Perm (Fin (d+4))))
   have hx'G:x' ∈ G:=subset_closure (by simp)
   have hz'G:z' ∈ G:=subset_closure (by simp)
   have hstep_z : ∀ v:Fin d,∃ g ∈ G,g (ι v) = ι (z v):=fun v => by
     by_cases hv1:v=u₁
     · subst hv1;exact ⟨z' ^ 3,Subgroup.pow_mem G hz'G 3,hz'3_1⟩
     · by_cases hv3:v=u₃
       · subst hv3;exact ⟨z' ^ 3,Subgroup.pow_mem G hz'G 3,hz'3_3⟩
       · exact ⟨z',hz'G,hz_oth v hv1 hv3⟩
   have hreach_inl : ∀ a b:Fin d,∃ g ∈ G,g (ι a) = ι b:=fun a b => by
     rcases (_bt hxyz).mp htr a b with ⟨g0,hg0,rfl⟩
     induction hg0 using closure_induction generalizing a with
     | mem s hs =>
       simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl
       · exact ⟨x',hx'G,hx_inl a⟩
       · exact hstep_z a
     | one => exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,heq1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
     | inv f _ ih =>
       rcases ih (f⁻¹ a) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,G.inv_mem hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
   have hfrom_u1 : ∀ w:Fin (d+4),∃ g ∈ G,g (ι u₁)=w:=fun w => by
     obtain ⟨sw,rfl⟩:=finSumFinEquiv.surjective w
     cases sw with
     | inl b => exact hreach_inl u₁ b
     | inr k =>
       fin_cases k
       · exact ⟨z' * z',G.mul_mem hz'G hz'G,by rw [Perm.mul_apply,hzu1',hza1];rfl⟩
       · exact ⟨z',hz'G,hzu1'⟩
       · rcases hreach_inl u₁ u₃ with ⟨g,hg,hgu⟩
         exact ⟨z' * z' * g,G.mul_mem (G.mul_mem hz'G hz'G) hg,by
           rw [Perm.mul_apply,Perm.mul_apply,hgu,hzu3',hza3];rfl⟩
       · rcases hreach_inl u₁ u₃ with ⟨g,hg,hgu⟩
         exact ⟨z' * g,G.mul_mem hz'G hg,by rw [Perm.mul_apply,hgu,hzu3'];rfl⟩
   intro i j;rcases hfrom_u1 i with ⟨gi,hgi,hi⟩;rcases hfrom_u1 j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩

 have hz_sc1:z.SameCycle u₁ p₁ := ⟨1,by simpa using hzu1⟩
 have hz_sc3:z.SameCycle u₃ p₃ := ⟨1,by simpa using hzu3⟩
 have hoLz1:oL z u₁ = oL z p₁ := _b hz_sc1;have hoLz3:oL z u₃ = oL z p₃ := _b hz_sc3
 have hz'_sc1:z'.SameCycle (ι u₁) (ι p₁):=⟨((3 : ℕ) : ℤ),by
   rw [zpow_natCast,hz'3_1,hzu1]⟩
 have hz'_sc3:z'.SameCycle (ι u₃) (ι p₃):=⟨((3 : ℕ) : ℤ),by
   rw [zpow_natCast,hz'3_3,hzu3]⟩
 refine ⟨x',y',z',ι,hxyz',htr',hfx',hy_diff,hy_same,?_,?_⟩
 · intro hdz;have hdu : ¬ z.SameCycle u₁ u₃ := fun h => hdz (hz_sc1.symm.trans (h.trans hz_sc3));rcases hz_diff hdu with ⟨hfz',ho1,ho3,hns'⟩;rw [hoLz1,hoLz3] at hfz';rw [hoLz1] at ho1;rw [hoLz3] at ho3;refine ⟨hfz',(_b hz'_sc1).symm.trans ho1,(_b hz'_sc3).symm.trans ho3,?_⟩;intro hsc;exact hns' (hz'_sc1.trans (hsc.trans hz'_sc3.symm))
 · intro hsz;have hsu:z.SameCycle u₁ u₃ := hz_sc1.trans (hsz.trans hz_sc3.symm);rcases hz_same hsu with ⟨hfz',ho1,hsc'⟩;rw [hoLz1] at hfz' ho1;exact ⟨hfz',(_b hz'_sc1).symm.trans ho1,hz'_sc1.symm.trans (hsc'.trans hz'_sc3)⟩

private lemma _cd {d w₁ v₁ w₂ v₂ : ℕ} {a br cr:Multiset ℕ}
   (ht:_bw d a (w₁ ::ₘ w₂ ::ₘ br) (v₁ ::ₘ v₂ ::ₘ cr) w₁ v₁ w₂ v₂) :
   _bw (d+4) (2::ₘ2::ₘa)
     ((w₁ + 2)::ₘ(w₂ + 2)::ₘbr) ((v₁ + 2)::ₘ(v₂ + 2)::ₘcr)
     (w₁ + 2) (v₁ + 2) (w₂ + 2) (v₂ + 2):=by
 rcases ht with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hy2,hz2,hny,hnz⟩;have hu12:u₁ ≠ u₂ := fun h => hny (h ▸ SameCycle.refl y u₁)
 rcases _br hxyz htr hu12 with
   ⟨x',y',z',ι,hxyz',htr',hfx',hy_diff,_,hz_diff,_⟩
 rcases hy_diff hny with ⟨hfy',hoLy1,hoLy2,hny'⟩;rcases hz_diff hnz with ⟨hfz',hoLz1,hoLz2,hnz'⟩;rw [hfy,hy1,hy2] at hfy';rw [hy1] at hoLy1;rw [hy2] at hoLy2;rw [hfz,hz1,hz2] at hfz';rw [hz1] at hoLz1;rw [hz2] at hoLz2
 have hfy'':fullCycleType y'=(w₁ + 2)::ₘ(w₂ + 2)::ₘbr:=by
   have hc:fullCycleType y'+{w₁,w₂}=((w₁ + 2)::ₘ(w₂ + 2)::ₘbr)+{w₁,w₂}:=by
     rw [hfy',_o,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfz'':fullCycleType z'=(v₁ + 2)::ₘ(v₂ + 2)::ₘcr:=by
   have hc:fullCycleType z'+{v₁,v₂}=((v₁ + 2)::ₘ(v₂ + 2)::ₘcr)+{v₁,v₂}:=by
     rw [hfz',_o,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 exact ⟨x',y',z',ι u₁,ι u₂,hxyz',htr',by rw [hfx',hfx],hfy'',hfz'',
   hoLy1,hoLz1,hoLy2,hoLz2,hny',hnz'⟩

private def _cy (d : ℕ) (a b c:Multiset ℕ) (w v₁ v₂ : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u₁ u₂ : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
   u₁ ≠ u₂ ∧ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂ ∧
   oL y u₁ = w∧oL z u₁ = v₁ ∧ oL z u₂ = v₂

private lemma _bG {d w v₁ v₂ : ℕ} {a br cr:Multiset ℕ}
   (ht:_cy d a (w::ₘbr) (v₁ ::ₘ v₂ ::ₘ cr) w v₁ v₂) :
   ∃ x y z:Perm (Fin (d+4)),
     fullCycleType x=2::ₘ2::ₘa ∧
     fullCycleType y=(w+4)::ₘbr ∧
     fullCycleType z=(v₁ + 2)::ₘ(v₂ + 2)::ₘcr ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,hne,hsy,hnz,hy1,hz1,hz2⟩
 rcases _br hxyz htr hne with
   ⟨x',y',z',_,hxyz',htr',hfx',_,hy_same,hz_diff,_⟩
 rcases hy_same hsy with ⟨hfy',_,_⟩;rcases hz_diff hnz with ⟨hfz',_,_,_⟩;rw [hfy,hy1] at hfy';rw [hfz,hz1,hz2] at hfz'
 have hfy'':fullCycleType y'=(w+4)::ₘbr:=by
   exact add_right_cancel (by rw [hfy'];simp only [← singleton_add];abel)
 have hfz'':fullCycleType z'=(v₁ + 2)::ₘ(v₂ + 2)::ₘcr:=by
   have hc:fullCycleType z'+{v₁,v₂}=((v₁ + 2)::ₘ(v₂ + 2)::ₘcr)+{v₁,v₂}:=by
     rw [hfz',_o,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 exact ⟨x',y',z',by rw [hfx',hfx],hfy'',hfz'',hxyz',htr'⟩

private lemma _c3 {d w v : ℕ} {br cr:Multiset ℕ}
   (hfd:br.card+cr.card+1≤ d)
   (ht:_I d (w::ₘbr) (v::ₘcr) w v) :
   _cy (d+2)
     ((br.card+cr.card+3)::ₘMultiset.replicate (d - (br.card+cr.card+1)) 1)
     ((w+2)::ₘbr) (1::ₘ1::ₘv::ₘcr) (w+2) 1 1:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,_⟩;set f:=br.card+cr.card+1
 have hf_eq:(w::ₘbr).card+(v::ₘcr).card - 1=f:=by
   simp only [card_cons,f];omega
 rw [hf_eq] at hfx
 have hf1:1≤ f:=by dsimp only [f];omega
 rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _P hxyz htr hf1 hfx hg u with ⟨e₁,he₁_y,he₁_x⟩;have hoe₁_y:oL y e₁ = w:=(_b he₁_y).symm.trans hyu;have hoe₁_x:oL x (y e₁)=f:=(_b he₁_x).symm.trans hg
 rcases _by hxyz htr e₁ with
   ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy₁_0,hz₁_0,_,_,_,_⟩
 set x₁ := _i x * swap (y e₁).succ (0:Fin (d+1));set y₁ := _i y * swap e₁.succ (0:Fin (d+1));set z₁ := _i z
 have hfx₁_eq:fullCycleType x₁ = (f+1)::ₘMultiset.replicate (d - f) 1:=by
   rw [hoe₁_x,hfx] at hfx₁
   exact add_right_cancel (by rw [hfx₁];simp only [← singleton_add];abel)
 have hfy₁_eq:fullCycleType y₁ = (w+1)::ₘbr:=by
   rw [hoe₁_y,hfy] at hfy₁
   exact add_right_cancel (by rw [hfy₁];simp only [← singleton_add];abel)
 have hfz₁_eq:fullCycleType z₁ = 1::ₘv::ₘcr:=by rw [hfz₁,hfz,_r]
 have hy₁_0':oL y₁ 0=w+1:=by rw [hy₁_0,hoe₁_y]
 have hrep1:d+1 - (f+1)=d - f:=by omega
 have hfx₁_r1:fullCycleType x₁ = (f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
   rwa [hrep1]
 rcases _a (hfx₁_r1 ▸ mem_cons_self (f+1) _) with ⟨g₁,hg₁⟩
 rcases _P hxyz₁ htr₁ (by omega) hfx₁_r1 hg₁ (0:Fin (d+1)) with ⟨e₂,he₂_y,he₂_x⟩
 have hoe₂_y:oL y₁ e₂ = w+1:=(_b he₂_y).symm.trans hy₁_0';have hoe₂_x:oL x₁ (y₁ e₂)=f+1:=(_b he₂_x).symm.trans hg₁
 rcases _by hxyz₁ htr₁ e₂ with
   ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hy₂_0,hz₂_0,hy₂_sc0,_,hy₂_same,hz₂_succ⟩
 set x₂ := _i x₁ * swap (y₁ e₂).succ (0:Fin (d+2));set y₂ := _i y₁ * swap e₂.succ (0:Fin (d+2));set z₂ := _i z₁
 have hfx₂_eq:fullCycleType x₂ = (br.card+cr.card+3)::ₘMultiset.replicate (d - f) 1:=by
   rw [hoe₂_x,hfx₁_eq] at hfx₂
   have h1:fullCycleType x₂ + {f+1}=((f+2)::ₘMultiset.replicate (d - f) 1)+{f+1}:=by
     rw [hfx₂];simp only [← singleton_add];abel
   have h2:=add_right_cancel h1
   simpa only [f,show br.card+cr.card+1+2=br.card+cr.card+3 by omega] using h2
 have hfy₂_eq:fullCycleType y₂ = (w+2)::ₘbr:=by
   rw [hoe₂_y,hfy₁_eq] at hfy₂
   exact add_right_cancel (by rw [hfy₂];simp only [← singleton_add];abel)
 have hfz₂_eq:fullCycleType z₂ = 1::ₘ1::ₘv::ₘcr:=by
   rw [hfz₂,hfz₁_eq,_r]
 let p₁ : Fin (d+2):=0;let p₂ : Fin (d+2):=(0:Fin (d+1)).succ;have hp12:p₁ ≠ p₂ := (Fin.succ_ne_zero _).symm
 have hsy:y₂.SameCycle p₁ p₂ := by
   have h1:=(hy₂_same (0:Fin (d+1)) he₂_y.symm).2;exact hy₂_sc0.symm.trans h1
 have hnz : ¬ z₂.SameCycle p₁ p₂ := fun h => _e z₁ 0 h.symm
 have hoLy_p1:oL y₂ p₁ = w+2:=by rw [hy₂_0,hoe₂_y]
 have hoLz_p2:oL z₂ p₂ = 1:=by rw [(hz₂_succ 0).1,hz₁_0]
 exact ⟨x₂,y₂,z₂,p₁,p₂,hxyz₂,htr₂,hfx₂_eq,hfy₂_eq,hfz₂_eq,hp12,hsy,hnz,
   hoLy_p1,hz₂_0,hoLz_p2⟩

private lemma _cB :
   ∃ (x y z:Perm (Fin 4)) (u:Fin 4),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={2,2} ∧
     fullCycleType y={3,1} ∧
     fullCycleType z={3,1} ∧
     oL y u=3∧oL z u=1:=by
 let x:Perm (Fin 4):=_s [[0,1],[2,3]];let y:Perm (Fin 4):=_s [[0,1,2]];let z:Perm (Fin 4):=_s [[1,2,3]]
 have hfx:fullCycleType x={2,2}:=by
   have h:=_t x [[0,1],[2,3]] rfl (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hfy:fullCycleType y={3,1}:=by
   have h:=_t y [[0,1,2]] rfl (by decide) (by decide) (by decide)
   simpa [singleton_add] using h
 have hfz:fullCycleType z={3,1}:=by
   have h:=_t z [[1,2,3]] rfl (by decide) (by decide) (by decide)
   simpa [singleton_add] using h
 have hxyz:x * y * z=1:=by decide
 have htr:Transitive x y z:=by
   rw [_x hxyz];let G:=Subgroup.closure ({y,z}:Set (Perm (Fin 4)))
   have hyG:y ∈ G:=subset_closure (by simp)
   have hzG:z ∈ G:=subset_closure (by simp)
   have h0 : ∀ i:Fin 4,∃ g ∈ G,g 0=i:=fun i => by
     fin_cases i
     · exact ⟨1,G.one_mem,rfl⟩
     · exact ⟨y,hyG,by decide⟩
     · exact ⟨y * y,G.mul_mem hyG hyG,by decide⟩
     · exact ⟨z * (y * y),G.mul_mem hzG (G.mul_mem hyG hyG),by decide⟩
   intro i j;rcases h0 i with ⟨gi,hgi,hi⟩;rcases h0 j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hz0:oL z 0=1:=(_u z 0).mpr (by decide)
 have hy0:oL y 0=3:=by
   have hmem:=_a6 y 0;simp [hfy] at hmem;rcases hmem with h | h
   · exact h
   · exfalso;have h1:=(_u y 0).mp h;exact absurd h1 (by decide)
 exact ⟨x,y,z,0,hxyz,htr,hfx,hfy,hfz,hy0,hz0⟩

private lemma _cE {d f w v : ℕ} {br cr:Multiset ℕ}
   (ht:_G d f (w::ₘbr) (v::ₘcr) w v) :
   ∃ x y z:Perm (Fin (d+4)),
     fullCycleType x=f::ₘ2::ₘ2::ₘMultiset.replicate (d - f) 1 ∧
     fullCycleType y=(w+3)::ₘ1::ₘbr ∧
     fullCycleType z=(v+1)::ₘ3::ₘcr ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy₁,hz₁⟩;rcases _cB with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hy₂,hz₂⟩;have hglue:=_b4 hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;let i₁ : Fin (d+4):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d+4):=finSumFinEquiv (Sum.inr u₂);have hny : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂;have hnz : ¬ (_d z₁ z₂).SameCycle i₁ i₂ := _l z₁ z₂ u₁ u₂
 have hfx':fullCycleType (_d x₁ x₂)=f::ₘ2::ₘ2::ₘMultiset.replicate (d - f) 1:=by
   rw [_n,hfx₁,hfx₂,_o];simp only [← singleton_add];abel
 have hfy':fullCycleType (_d y₁ y₂ * swap i₁ i₂)=(w+3)::ₘ1::ₘbr:=by
   have h:=_m (_d y₁ y₂) hny;rw [_n,_Q,_a0,hfy₁,hfy₂,hy₁,hy₂] at h
   have hc:fullCycleType (_d y₁ y₂ * swap i₁ i₂)+{w,3} =
       ((w+3)::ₘ1::ₘbr)+{w,3}:=by
     rw [h,_o,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfz':fullCycleType (swap i₁ i₂ * _d z₁ z₂)=(v+1)::ₘ3::ₘcr:=by
   have h:=_a1 (_d z₁ z₂) hnz;rw [_n,_Q,_a0,hfz₁,hfz₂,hz₁,hz₂] at h
   have hc:fullCycleType (swap i₁ i₂ * _d z₁ z₂)+{v,1} =
       ((v+1)::ₘ3::ₘcr)+{v,1}:=by
     rw [h,_o,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 exact ⟨_,_,_,hfx',hfy',hfz',hglue.1,hglue.2⟩

private lemma _cC :
   ∃ (x y z:Perm (Fin 5)) (u:Fin 5),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={2,2,1} ∧
     fullCycleType y={3,2} ∧
     fullCycleType z={3,2} ∧
     oL y u=2∧oL z u=2:=by
 let x:Perm (Fin 5):=_s [[0,1],[2,3]];let y:Perm (Fin 5):=_s [[0,2,4],[1,3]];let z:Perm (Fin 5):=_s [[0,3],[1,4,2]]
 have hfx:fullCycleType x={2,2,1}:=by
   have h:=_t x [[0,1],[2,3]] rfl (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hfy:fullCycleType y={3,2}:=by
   have h:=_t y [[0,2,4],[1,3]] rfl (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hfz:fullCycleType z={3,2}:=by
   have h:=_t z [[0,3],[1,4,2]] rfl (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hxyz:x * y * z=1:=by decide
 have htr:Transitive x y z:=by
   rw [_x hxyz];let G:=Subgroup.closure ({y,z}:Set (Perm (Fin 5)))
   have hyG:y ∈ G:=subset_closure (by simp)
   have hzG:z ∈ G:=subset_closure (by simp)
   have h0 : ∀ i:Fin 5,∃ g ∈ G,g 0=i:=fun i => by
     fin_cases i
     · exact ⟨1,G.one_mem,rfl⟩
     · exact ⟨y * z,G.mul_mem hyG hzG,by decide⟩
     · exact ⟨y,hyG,by decide⟩
     · exact ⟨z,hzG,by decide⟩
     · exact ⟨y * y,G.mul_mem hyG hyG,by decide⟩
   intro i j;rcases h0 i with ⟨gi,hgi,hi⟩;rcases h0 j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hy3:oL y 3=2:=_a4 (by decide) (by decide)
 have hz3:oL z 3=2:=_a4 (by decide) (by decide)
 exact ⟨x,y,z,3,hxyz,htr,hfx,hfy,hfz,hy3,hz3⟩

private lemma _cF {d f w v : ℕ} {br cr:Multiset ℕ}
   (ht:_G d f (w::ₘbr) (v::ₘcr) w v) :
   ∃ x y z:Perm (Fin (d+5)),
     fullCycleType x=f::ₘ2::ₘ2::ₘ1::ₘMultiset.replicate (d - f) 1 ∧
     fullCycleType y=(w+2)::ₘ3::ₘbr ∧
     fullCycleType z=(v+2)::ₘ3::ₘcr ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy₁,hz₁⟩;rcases _cC with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hy₂,hz₂⟩;have hglue:=_b4 hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;let i₁ : Fin (d+5):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d+5):=finSumFinEquiv (Sum.inr u₂);have hny : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂;have hnz : ¬ (_d z₁ z₂).SameCycle i₁ i₂ := _l z₁ z₂ u₁ u₂
 have hfx':fullCycleType (_d x₁ x₂) =
     f::ₘ2::ₘ2::ₘ1::ₘMultiset.replicate (d - f) 1:=by
   rw [_n,hfx₁,hfx₂];have h3:({2,2,1}:Multiset ℕ)={2}+{2}+{1}:=rfl;rw [h3];simp only [← singleton_add];abel
 have hfy':fullCycleType (_d y₁ y₂ * swap i₁ i₂)=(w+2)::ₘ3::ₘbr:=by
   have h:=_m (_d y₁ y₂) hny;rw [_n,_Q,_a0,hfy₁,hfy₂,hy₁,hy₂] at h
   have hc:fullCycleType (_d y₁ y₂ * swap i₁ i₂)+{w,2} =
       ((w+2)::ₘ3::ₘbr)+{w,2}:=by
     rw [h,_o,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfz':fullCycleType (swap i₁ i₂ * _d z₁ z₂)=(v+2)::ₘ3::ₘcr:=by
   have h:=_a1 (_d z₁ z₂) hnz;rw [_n,_Q,_a0,hfz₁,hfz₂,hz₁,hz₂] at h
   have hc:fullCycleType (swap i₁ i₂ * _d z₁ z₂)+{v,2} =
       ((v+2)::ₘ3::ₘcr)+{v,2}:=by
     rw [h,_o,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 exact ⟨_,_,_,hfx',hfy',hfz',hglue.1,hglue.2⟩

private lemma _cD :
   ∃ (x y z:Perm (Fin 7)) (u:Fin 7),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={3,2,2} ∧
     fullCycleType y={3,3,1} ∧
     fullCycleType z={3,2,2} ∧
     oL x (y u)=3∧oL y u=1:=by
 let x:Perm (Fin 7):=_s [[0,1,2],[3,4],[5,6]];let y:Perm (Fin 7):=_s [[1,3,5],[2,6,4]];let z:Perm (Fin 7):=_s [[0,4,1],[2,5],[3,6]]
 have hfx:fullCycleType x={3,2,2}:=by
   have h:=_t x [[0,1,2],[3,4],[5,6]] rfl
     (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hfy:fullCycleType y={3,3,1}:=by
   have h:=_t y [[1,3,5],[2,6,4]] rfl
     (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hfz:fullCycleType z={3,2,2}:=by
   have h:=_t z [[0,4,1],[2,5],[3,6]] rfl
     (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hxyz:x * y * z=1:=by decide
 have htr:Transitive x y z:=by
   rw [_x hxyz];let G:=Subgroup.closure ({y,z}:Set (Perm (Fin 7)))
   have hyG:y ∈ G:=subset_closure (by simp)
   have hzG:z ∈ G:=subset_closure (by simp)
   have h0 : ∀ i:Fin 7,∃ g ∈ G,g 0=i:=fun i => by
     fin_cases i
     · exact ⟨1,G.one_mem,rfl⟩
     · exact ⟨z * z,G.mul_mem hzG hzG,by decide⟩
     · exact ⟨y * z,G.mul_mem hyG hzG,by decide⟩
     · exact ⟨y * (z * z),G.mul_mem hyG (G.mul_mem hzG hzG),by decide⟩
     · exact ⟨z,hzG,by decide⟩
     · exact ⟨z * (y * z),G.mul_mem hzG (G.mul_mem hyG hzG),by decide⟩
     · exact ⟨y * (y * z),G.mul_mem hyG (G.mul_mem hyG hzG),by decide⟩
   intro i j;rcases h0 i with ⟨gi,hgi,hi⟩;rcases h0 j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hy0_fix:y 0=0:=by decide
 have hoLy0:oL y 0=1:=(_u y 0).mpr hy0_fix
 have hoLx0:oL x (y 0)=3:=by
   rw [hy0_fix]
   have hper:(x ^ 3) 0=0:=by decide
   exact (_b3 x 0 3 (by omega) hper (by
     intro a b ha hb hab
     interval_cases a <;> interval_cases b <;> first | rfl | exact absurd hab (by decide))).1
 exact ⟨x,y,z,0,hxyz,htr,hfx,hfy,hfz,hoLx0,hoLy0⟩

private lemma _ct {d f w : ℕ} {br c:Multiset ℕ}
   (hf1:1≤ f) (ht:_aF d f (w::ₘbr) c) :
   ∃ x y z:Perm (Fin (d+7)),
     fullCycleType x=(f+3)::ₘ2::ₘ2::ₘMultiset.replicate (d - f) 1 ∧
     fullCycleType y=(w+1)::ₘ3::ₘ3::ₘbr ∧
     fullCycleType z=3::ₘ2::ₘ2::ₘc ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht with ⟨x₁,y₁,z₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁⟩;rcases _cD with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hx₂,hy₂⟩;rcases _a (hfx₁ ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _a (hfy₁ ▸ mem_cons_self w br) with ⟨u₀,hu₀⟩;rcases _P hxyz₁ htr₁ hf1 hfx₁ hg u₀ with ⟨u₁,hu₁_y,hu₁_x⟩;have hoLy₁ : oL y₁ u₁ = w:=(_b hu₁_y).symm.trans hu₀;have hoLx₁ : oL x₁ (y₁ u₁)=f:=(_b hu₁_x).symm.trans hg;let i₁ : Fin (d+7):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d+7):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d+7):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (d+7):=finSumFinEquiv (Sum.inr (y₂ u₂));have hxyz':=_aQ hxyz₁ hxyz₂ u₁ u₂;have htr':=_aC hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnx : ¬ (_d x₁ x₂).SameCycle j₁ j₂ := _l x₁ x₂ (y₁ u₁) (y₂ u₂)
 have hny : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂
 have hfx':fullCycleType (_d x₁ x₂ * swap j₁ j₂) =
     (f+3)::ₘ2::ₘ2::ₘMultiset.replicate (d - f) 1:=by
   have h:=_m (_d x₁ x₂) hnx;rw [_n,_Q,_a0,hfx₁,hfx₂,hoLx₁,hx₂] at h;have h3:({3,2,2}:Multiset ℕ)={3}+{2}+{2}:=rfl;rw [h3] at h
   have hc:fullCycleType (_d x₁ x₂ * swap j₁ j₂)+{f,3} =
       ((f+3)::ₘ2::ₘ2::ₘMultiset.replicate (d - f) 1)+{f,3}:=by
     rw [h,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfy':fullCycleType (_d y₁ y₂ * swap i₁ i₂)=(w+1)::ₘ3::ₘ3::ₘbr:=by
   have h:=_m (_d y₁ y₂) hny;rw [_n,_Q,_a0,hfy₁,hfy₂,hoLy₁,hy₂] at h;have h3:({3,3,1}:Multiset ℕ)={3}+{3}+{1}:=rfl;rw [h3] at h
   have hc:fullCycleType (_d y₁ y₂ * swap i₁ i₂)+{w,1} =
       ((w+1)::ₘ3::ₘ3::ₘbr)+{w,1}:=by
     rw [h,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfz':fullCycleType (_d z₁ z₂)=3::ₘ2::ₘ2::ₘc:=by
   rw [_n,hfz₁,hfz₂];have h3:({3,2,2}:Multiset ℕ)={3}+{2}+{2}:=rfl;rw [h3];simp only [← singleton_add];abel
 exact ⟨_,_,_,hfx',hfy',hfz',hxyz',htr'⟩

private lemma _cA :
   ∃ (x y z:Perm (Fin 10)) (u:Fin 10),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={5,2,2,1} ∧
     fullCycleType y={3,3,3,1} ∧
     fullCycleType z={3,3,3,1} ∧
     oL x (y u)=5∧oL y u=1:=by
 let x:Perm (Fin 10):=_s [[0,1,2,3,4],[5,6],[7,8]];let y:Perm (Fin 10):=_s [[1,8,9],[2,7,4],[3,5,6]];let z:Perm (Fin 10):=_s [[0,7,1],[2,9,8],[3,4,6]];let fx:Fin 10→ Fin 10 := ![1,2,3,4,0,6,5,8,7,9];let fy:Fin 10→ Fin 10 := ![0,8,7,5,2,6,3,4,9,1];let fz:Fin 10→ Fin 10 := ![7,0,9,4,6,5,3,1,2,8]
 have hx : ∀ i:Fin 10,x i=fx i:=fun i => by fin_cases i <;> decide
 have hy : ∀ i:Fin 10,y i=fy i:=fun i => by fin_cases i <;> decide
 have hz : ∀ i:Fin 10,z i=fz i:=fun i => by fin_cases i <;> decide
 have hfx:fullCycleType x={5,2,2,1}:=by
   have h:=_t x [[0,1,2,3,4],[5,6],[7,8]] rfl
     (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hfy:fullCycleType y={3,3,3,1}:=by
   have h:=_t y [[1,8,9],[2,7,4],[3,5,6]] rfl
     (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hfz:fullCycleType z={3,3,3,1}:=by
   have h:=_t z [[0,7,1],[2,9,8],[3,4,6]] rfl
     (by decide) (by decide) (by decide)
   exact h.trans (by decide)
 have hxyz:x * y * z=1:=by
   apply Equiv.ext;intro i;simp only [Perm.mul_apply,Perm.one_apply,hx,hy,hz]
   revert i;decide
 have htr:Transitive x y z:=by
   rw [_x hxyz];let G:=Subgroup.closure ({y,z}:Set (Perm (Fin 10)))
   have hyG:y ∈ G:=subset_closure (by simp)
   have hzG:z ∈ G:=subset_closure (by simp)
   have hreach : ∀ i:Fin 10,∃ g ∈ G,g 0=i:=fun i => by
     fin_cases i
     · exact ⟨1,G.one_mem,rfl⟩
     · exact ⟨z * z,G.mul_mem hzG hzG,by simp [Perm.mul_apply,hz];decide⟩
     · exact ⟨y * (y * z),G.mul_mem hyG (G.mul_mem hyG hzG),by simp [Perm.mul_apply,hy,hz];decide⟩
     · exact ⟨y * (z * (y * z)),G.mul_mem hyG (G.mul_mem hzG (G.mul_mem hyG hzG)),by
         simp [Perm.mul_apply,hy,hz];decide⟩
     · exact ⟨y * z,G.mul_mem hyG hzG,by simp [Perm.mul_apply,hy,hz];decide⟩
     · exact ⟨y * (y * (z * (y * z))),
         G.mul_mem hyG (G.mul_mem hyG (G.mul_mem hzG (G.mul_mem hyG hzG))),by
         simp [Perm.mul_apply,hy,hz];decide⟩
     · exact ⟨z * (y * z),G.mul_mem hzG (G.mul_mem hyG hzG),by simp [Perm.mul_apply,hy,hz];decide⟩
     · exact ⟨z,hzG,by simp [hz];decide⟩
     · exact ⟨y * (z * z),G.mul_mem hyG (G.mul_mem hzG hzG),by simp [Perm.mul_apply,hy,hz];decide⟩
     · exact ⟨z * (y * (y * z)),G.mul_mem hzG (G.mul_mem hyG (G.mul_mem hyG hzG)),by
         simp [Perm.mul_apply,hy,hz];decide⟩
   intro i j;rcases hreach i with ⟨gi,hgi,hi⟩;rcases hreach j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hy0_fix:y 0=0:=by rw [hy 0];decide
 have hoLy0:oL y 0=1:=(_u y 0).mpr hy0_fix
 have hx_pow : ∀ k : ℕ,(x ^ k) 0=(fx^[k]) 0:=fun k => by
   induction k with
   | zero => rfl
   | succ k ih => rw [pow_succ',Perm.mul_apply,ih,Function.iterate_succ_apply',hx]
 have hoLx0:oL x (y 0)=5:=by
   rw [hy0_fix]
   have hper:(x ^ 5) 0=0:=by rw [hx_pow 5];decide
   exact (_b3 x 0 5 (by omega) hper (by
     intro a b ha hb hab;rw [hx_pow a,hx_pow b] at hab
     interval_cases a <;> interval_cases b <;> first | rfl | exact absurd hab (by decide))).1
 exact ⟨x,y,z,0,hxyz,htr,hfx,hfy,hfz,hoLx0,hoLy0⟩

private lemma _cs {d f w : ℕ} {br c:Multiset ℕ}
   (hf1:1≤ f) (ht:_aF d f (w::ₘbr) c) :
   ∃ x y z:Perm (Fin (d+10)),
     fullCycleType x=(f+5)::ₘ2::ₘ2::ₘ1::ₘMultiset.replicate (d - f) 1 ∧
     fullCycleType y=(w+1)::ₘ3::ₘ3::ₘ3::ₘbr ∧
     fullCycleType z=3::ₘ3::ₘ3::ₘ1::ₘc ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht with ⟨x₁,y₁,z₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁⟩;rcases _cA with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hx₂,hy₂⟩;rcases _a (hfx₁ ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _a (hfy₁ ▸ mem_cons_self w br) with ⟨u₀,hu₀⟩;rcases _P hxyz₁ htr₁ hf1 hfx₁ hg u₀ with ⟨u₁,hu₁_y,hu₁_x⟩;have hoLy₁ : oL y₁ u₁ = w:=(_b hu₁_y).symm.trans hu₀;have hoLx₁ : oL x₁ (y₁ u₁)=f:=(_b hu₁_x).symm.trans hg;let i₁ : Fin (d+10):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d+10):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d+10):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (d+10):=finSumFinEquiv (Sum.inr (y₂ u₂));have hxyz':=_aQ hxyz₁ hxyz₂ u₁ u₂;have htr':=_aC hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnx : ¬ (_d x₁ x₂).SameCycle j₁ j₂ := _l x₁ x₂ (y₁ u₁) (y₂ u₂)
 have hny : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂
 have hfx':fullCycleType (_d x₁ x₂ * swap j₁ j₂) =
     (f+5)::ₘ2::ₘ2::ₘ1::ₘMultiset.replicate (d - f) 1:=by
   have h:=_m (_d x₁ x₂) hnx;rw [_n,_Q,_a0,hfx₁,hfx₂,hoLx₁,hx₂] at h;have h4:({5,2,2,1}:Multiset ℕ)={5}+{2}+{2}+{1}:=rfl;rw [h4] at h
   have hc:fullCycleType (_d x₁ x₂ * swap j₁ j₂)+{f,5} =
       ((f+5)::ₘ2::ₘ2::ₘ1::ₘMultiset.replicate (d - f) 1)+{f,5}:=by
     rw [h,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfy':fullCycleType (_d y₁ y₂ * swap i₁ i₂)=(w+1)::ₘ3::ₘ3::ₘ3::ₘbr:=by
   have h:=_m (_d y₁ y₂) hny;rw [_n,_Q,_a0,hfy₁,hfy₂,hoLy₁,hy₂] at h;have h4:({3,3,3,1}:Multiset ℕ)={3}+{3}+{3}+{1}:=rfl;rw [h4] at h
   have hc:fullCycleType (_d y₁ y₂ * swap i₁ i₂)+{w,1} =
       ((w+1)::ₘ3::ₘ3::ₘ3::ₘbr)+{w,1}:=by
     rw [h,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfz':fullCycleType (_d z₁ z₂)=3::ₘ3::ₘ3::ₘ1::ₘc:=by
   rw [_n,hfz₁,hfz₂];have h4:({3,3,3,1}:Multiset ℕ)={3}+{3}+{3}+{1}:=rfl;rw [h4];simp only [← singleton_add];abel
 exact ⟨_,_,_,hfx',hfy',hfz',hxyz',htr'⟩

private lemma _bn {d w₁ v₁ w₂ v₂ w₃ v₃ : ℕ} {br cr:Multiset ℕ}
   (_hfd:br.card+cr.card+5≤ d)
   (ht:_B d (w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ br) (v₁ ::ₘ v₂ ::ₘ v₃ ::ₘ cr) w₁ v₁ w₂ v₂) :
   _bw (d+2)
     ((br.card+cr.card+7)::ₘMultiset.replicate (d - (br.card+cr.card+5)) 1)
     (w₁ ::ₘ w₂ ::ₘ (w₃ + 2)::ₘbr) (v₁ ::ₘ v₂ ::ₘ (v₃ + 2)::ₘcr) w₁ v₁ w₂ v₂ := by
 rcases ht with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hy2,hz2,hny12,hnz12⟩;set f:=br.card+cr.card+5
 have hf_eq:(w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ br).card+(v₁ ::ₘ v₂ ::ₘ v₃ ::ₘ cr).card - 1=f:=by
   simp only [card_cons,f];omega
 rw [hf_eq] at hfx
 have hf1:1≤ f:=by dsimp only [f];omega
 rcases _a (hfx ▸ mem_cons_self f _) with ⟨g,hg⟩
 obtain ⟨u₃,hny13,hny23,hy3⟩ :=
   _aG y u₁ u₂ (k:=w₃) (rest:=br) hny12 (by rw [hy1,hy2];exact hfy)
 obtain ⟨v₃d,hnz13,hnz23,hz3⟩ :=
   _aG z u₁ u₂ (k:=v₃) (rest:=cr) hnz12 (by rw [hz1,hz2];exact hfz)
 rcases _P hxyz htr hf1 hfx hg u₃ with ⟨e₁,he₁_y,he₁_x⟩;rcases _ab hxyz htr hf1 hfx hg v₃d with ⟨e₂,he₂_z,he₂_x⟩;have hoe₁_y:oL y e₁ = w₃ := (_b he₁_y).symm.trans hy3;have hoe₂_z:oL z e₂ = v₃ := (_b he₂_z).symm.trans hz3;have hoe₁_x:oL x (y e₁)=f:=(_b he₁_x).symm.trans hg;have hny_e1_1 : ¬ y.SameCycle e₁ u₁ := fun h => hny13 (he₁_y.trans h).symm;have hny_e1_2 : ¬ y.SameCycle e₁ u₂ := fun h => hny23 (he₁_y.trans h).symm;have hnz_e2_1 : ¬ z.SameCycle e₂ u₁ := fun h => hnz13 (he₂_z.trans h).symm;have hnz_e2_2 : ¬ z.SameCycle e₂ u₂ := fun h => hnz23 (he₂_z.trans h).symm
 rcases _by hxyz htr e₁ with
   ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hoLy₁_0,hoLz₁_0,hy1_sc0,hy1_other,_,hoLz₁_succ⟩
 set x₁ := _i x * swap (y e₁).succ (0:Fin (d+1));set y₁ := _i y * swap e₁.succ (0:Fin (d+1));set z₁ := _i z
 have hfx₁_eq:fullCycleType x₁ = (f+1)::ₘMultiset.replicate (d - f) 1:=by
   rw [hoe₁_x,hfx] at hfx₁
   exact add_right_cancel (by rw [hfx₁];simp only [← singleton_add];abel)
 have hfy₁_eq:fullCycleType y₁ = w₁ ::ₘ w₂ ::ₘ (w₃ + 1)::ₘbr:=by
   rw [hoe₁_y,hfy] at hfy₁
   exact add_right_cancel (by rw [hfy₁];simp only [← singleton_add];abel)
 have hfz₁_eq:fullCycleType z₁ = 1::ₘv₁ ::ₘ v₂ ::ₘ v₃ ::ₘ cr:=by
   rw [hfz₁,hfz,_r]
 have hnx₁ : ¬ (_i x).SameCycle (y e₁).succ 0:=_e x (y e₁)
 have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ)=f+1:=by
   have hleft:oL x₁ (y e₁).succ=f+1:=by
     rw [_M (_i x) hnx₁,_y,_T,hoe₁_x]
   by_cases heq:e₂ = e₁
   · subst heq
     have hy1_val:y₁ e₂.succ=0:=by
       show _i y (swap e₂.succ 0 e₂.succ)=0;rw [swap_apply_left,_H]
     rw [hy1_val]
     have hsc0:x₁.SameCycle (y e₂).succ 0 :=
       (_f (_i x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
     rw [← _b hsc0,hleft]
   · have hne:e₂.succ≠ e₁.succ:=fun h => heq (Fin.succ_injective _ h)
     have hy1_val:y₁ e₂.succ=(y e₂).succ:=by
       show _i y (swap e₁.succ 0 e₂.succ)=(y e₂).succ
       rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂),_A]
     rw [hy1_val]
     have hsc_e:(_i x).SameCycle (y e₁).succ (y e₂).succ :=
       (_q x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
     have hsc1:x₁.SameCycle (y e₁).succ (y e₂).succ :=
       (_f (_i x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
     rw [← _b hsc1,hleft]
 have hoLz₁_e₂ : oL z₁ e₂.succ=v₃ := (hoLz₁_succ e₂).1.trans hoe₂_z
 rcases _aT hxyz₁ htr₁ e₂.succ with
   ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hoLy₂_0,hoLz₂_0,hz₂_sc0,hz₂_other,_,hy₂_succ⟩
 set x₂ := _i x₁ * swap (y₁ e₂.succ).succ (0:Fin (d+2));set y₂ := _i y₁;set z₂ := swap e₂.succ.succ (0:Fin (d+2)) * _i z₁
 have hfx₂_eq:fullCycleType x₂ = (br.card+cr.card+7)::ₘMultiset.replicate (d - f) 1:=by
   rw [hoLx₁_ye₂,hfx₁_eq] at hfx₂
   have h1:=add_right_cancel (by rw [hfx₂];simp only [← singleton_add];abel :
     fullCycleType x₂ + {f+1}=((f+2)::ₘMultiset.replicate (d - f) 1)+{f+1})
   simpa only [f,show br.card+cr.card+5+2=br.card+cr.card+7 by omega] using h1
 have hfy₂_eq:fullCycleType y₂ = 1::ₘw₁ ::ₘ w₂ ::ₘ (w₃ + 1)::ₘbr:=by
   rw [hfy₂,hfy₁_eq,_r]
 have hfz₂_eq:fullCycleType z₂ = 1::ₘv₁ ::ₘ v₂ ::ₘ (v₃ + 1)::ₘcr:=by
   rw [hoLz₁_e₂,hfz₁_eq] at hfz₂
   exact add_right_cancel (by rw [hfz₂];simp only [← singleton_add];abel)
 set p₁ : Fin (d+2):=(0:Fin (d+1)).succ;set p₂ : Fin (d+2):=0;have hny₂ : ¬ y₂.SameCycle p₁ p₂ := _e y₁ 0;have hnz₁_0 : ¬ z₁.SameCycle e₂.succ 0:=_e z e₂;have hz₂_p₁ := hz₂_other (0:Fin (d+1)) hnz₁_0;have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
 have hoLy₂_p₁ : oL y₂ p₁ = w₃ + 1:=by rw [(hy₂_succ 0).1,hoLy₁_0,hoe₁_y]
 have hoLz₂_p₁ : oL z₂ p₁ = 1:=by rw [hz₂_p₁.1,hoLz₁_0]
 have hoLz₂_p₂ : oL z₂ p₂ = v₃ + 1:=by rw [hoLz₂_0,hoLz₁_e₂]
 rcases _aL hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃,htr₃,hfy₃,hfz₃⟩
 have hfy₃_eq:fullCycleType (y₂ * swap p₁ p₂)=w₁ ::ₘ w₂ ::ₘ (w₃ + 2)::ₘbr:=by
   rw [hoLy₂_p₁,hoLy₂_0,hfy₂_eq] at hfy₃
   have hc:fullCycleType (y₂ * swap p₁ p₂)+{w₃ + 1,1} =
       (w₁ ::ₘ w₂ ::ₘ (w₃ + 2)::ₘbr)+{w₃ + 1,1}:=by
     rw [hfy₃,_o];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfz₃_eq:fullCycleType (swap p₁ p₂ * z₂)=v₁ ::ₘ v₂ ::ₘ (v₃ + 2)::ₘcr:=by
   rw [hoLz₂_p₁,hoLz₂_p₂,hfz₂_eq] at hfz₃
   have hc:fullCycleType (swap p₁ p₂ * z₂)+{1,v₃ + 1} =
       (v₁ ::ₘ v₂ ::ₘ (v₃ + 2)::ₘcr)+{1,v₃ + 1}:=by
     rw [hfz₃,show 1+(v₃ + 1)=v₃ + 2 by omega,_o]
     simp only [← singleton_add];abel
   exact add_right_cancel hc

 have hny2_p1_u1 : ¬ y₂.SameCycle p₁ u₁.succ.succ:=fun h => by
   have h1:=((hy₂_succ 0).2 u₁.succ).mp h;exact (hy1_other u₁ hny_e1_1).2 (hy1_sc0.trans h1)
 have hny2_p2_u1 : ¬ y₂.SameCycle p₂ u₁.succ.succ:=fun h => _e y₁ u₁.succ h.symm
 have hny2_p1_u2 : ¬ y₂.SameCycle p₁ u₂.succ.succ:=fun h => by
   have h1:=((hy₂_succ 0).2 u₂.succ).mp h;exact (hy1_other u₂ hny_e1_2).2 (hy1_sc0.trans h1)
 have hny2_p2_u2 : ¬ y₂.SameCycle p₂ u₂.succ.succ:=fun h => _e y₁ u₂.succ h.symm
 have hnz1_e2_u1 : ¬ z₁.SameCycle e₂.succ u₁.succ:=fun h =>
   hnz_e2_1 (((hoLz₁_succ e₂).2 u₁).mp h)
 have hnz1_e2_u2 : ¬ z₁.SameCycle e₂.succ u₂.succ:=fun h =>
   hnz_e2_2 (((hoLz₁_succ e₂).2 u₂).mp h)
 have hnz2_p2_u1 : ¬ z₂.SameCycle p₂ u₁.succ.succ:=fun h =>
   (hz₂_other u₁.succ hnz1_e2_u1).2 (hz₂_sc0.trans h)
 have hnz2_p2_u2 : ¬ z₂.SameCycle p₂ u₂.succ.succ:=fun h =>
   (hz₂_other u₂.succ hnz1_e2_u2).2 (hz₂_sc0.trans h)
 have hnz2_p1_u1 : ¬ z₂.SameCycle p₁ u₁.succ.succ:=fun h => by
   have h1:=(_a3 z₁ e₂.succ 0 u₁.succ).mp h;exact _e z u₁ h1.symm
 have hnz2_p1_u2 : ¬ z₂.SameCycle p₁ u₂.succ.succ:=fun h => by
   have h1:=(_a3 z₁ e₂.succ 0 u₂.succ).mp h;exact _e z u₂ h1.symm
 refine ⟨x₂,y₂ * swap p₁ p₂,swap p₁ p₂ * z₂,u₁.succ.succ,u₂.succ.succ,
   hxyz₃,htr₃,hfx₂_eq,hfy₃_eq,hfz₃_eq,?_,?_,?_,?_,?_,?_⟩
 · rw [_K y₂ hny2_p1_u1 hny2_p2_u1,(hy₂_succ u₁.succ).1,(hy1_other u₁ hny_e1_1).1,hy1]
 · rw [_at z₂ hnz2_p1_u1 hnz2_p2_u1,(hz₂_other u₁.succ hnz1_e2_u1).1,(hoLz₁_succ u₁).1,hz1]
 · rw [_K y₂ hny2_p1_u2 hny2_p2_u2,(hy₂_succ u₂.succ).1,(hy1_other u₂ hny_e1_2).1,hy2]
 · rw [_at z₂ hnz2_p1_u2 hnz2_p2_u2,(hz₂_other u₂.succ hnz1_e2_u2).1,(hoLz₁_succ u₂).1,hz2]
 · intro hsc;have h2:=(_X y₂ hny2_p1_u1 hny2_p2_u1).mp hsc;have h1:=((hy₂_succ u₁.succ).2 u₂.succ).mp h2
   have h0:(_i y).SameCycle u₁.succ u₂.succ:=by
     have ha : ¬ (_i y).SameCycle e₁.succ u₁.succ:=fun h => hny_e1_1 ((_q y e₁ u₁).mp h);have hb : ¬ (_i y).SameCycle (0:Fin (d+1)) u₁.succ:=fun h => _e y u₁ h.symm;exact (_X (_i y) ha hb).mp h1
   exact hny12 ((_q y u₁ u₂).mp h0)
 · intro hsc;have h2:=(_am z₂ hnz2_p1_u1 hnz2_p2_u1).mp hsc;have h1:=(_a3 z₁ e₂.succ u₁.succ u₂.succ).mp h2;exact hnz12 (((hoLz₁_succ u₁).2 u₂).mp h1)

private lemma _bM {d w₁ v₁ w₂ v₂ : ℕ} {a br cr:Multiset ℕ}
   (ht:_bw d a (w₁ ::ₘ w₂ ::ₘ br) (v₁ ::ₘ v₂ ::ₘ cr) w₁ v₁ w₂ v₂) :
   ∃ x y z:Perm (Fin (d+4)),
     fullCycleType x=2::ₘ2::ₘa ∧
     fullCycleType y=(w₁ + 1)::ₘ(w₂ + 2)::ₘ1::ₘbr ∧
     fullCycleType z=(v₁ + 2)::ₘ(v₂ + 1)::ₘ1::ₘcr ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hy2,hz2,hny,hnz⟩

 rcases _bR hxyz htr u₁ with
   ⟨x₁,y₁,z₁,ι₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,_,_,_,hy₁_n,_,hz₁_n⟩
 have hfx₁':fullCycleType x₁ = 2::ₘa:=by
   rw [hfx₁,hfx,add_comm];rfl
 have hfy₁':fullCycleType y₁ = (w₁ + 1)::ₘw₂ ::ₘ 1::ₘbr:=by
   rw [hfy,hy1] at hfy₁
   exact add_right_cancel (by rw [hfy₁];simp only [← singleton_add];abel)
 have hfz₁':fullCycleType z₁ = (v₁ + 2)::ₘv₂ ::ₘ cr:=by
   rw [hfz,hz1] at hfz₁
   exact add_right_cancel (by rw [hfz₁];simp only [← singleton_add];abel)
 have hoLy₁_u2:oL y₁ (ι₁ u₂)=w₂ := (hy₁_n u₂ hny).2.trans hy2;have hoLz₁_u2:oL z₁ (ι₁ u₂)=v₂ := (hz₁_n u₂ hnz).2.1.trans hz2

 have hxyz₁_s:x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   calc x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = (y₁ * z₁ * x₁)⁻¹ := by group
     _=(x₁⁻¹ * (x₁ * y₁ * z₁) * x₁)⁻¹ := by group
     _=1:=by rw [hxyz₁];group
 have htr₁_s:Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   have hsub:Subgroup.closure ({x₁,y₁,z₁}:Set (Perm (Fin (d+2)))) ≤
       Subgroup.closure ({x₁⁻¹,z₁⁻¹,y₁⁻¹}:Set (Perm (Fin (d+2)))):=by
     rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
     rcases hs with rfl | rfl | rfl <;>
       exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr₁ i j with ⟨g,hg,hij⟩;exact ⟨g,hsub hg,hij⟩
 rcases _bR hxyz₁_s htr₁_s (ι₁ u₂) with
   ⟨x₂,y₂,z₂,_,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_,_,_,_,_,_,_⟩
 have hfx₂':fullCycleType x₂ = 2::ₘ2::ₘa:=by
   rw [hfx₂,_F,hfx₁',add_comm];rfl
 have hfy₂':fullCycleType y₂ = (v₁ + 2)::ₘ(v₂ + 1)::ₘ1::ₘcr:=by
   rw [_F,hfz₁',_bK,hoLz₁_u2] at hfy₂
   exact add_right_cancel (by rw [hfy₂];simp only [← singleton_add];abel)
 have hfz₂':fullCycleType z₂ = (w₁ + 1)::ₘ(w₂ + 2)::ₘ1::ₘbr:=by
   rw [_F,hfy₁',_bK,hoLy₁_u2] at hfz₂
   exact add_right_cancel (by rw [hfz₂];simp only [← singleton_add];abel)
 exact _aI ⟨x₂,y₂,z₂,hfx₂',hfy₂',hfz₂',hxyz₂,htr₂⟩

private lemma _aH {M:Multiset ℕ}
   (hpos : ∀ x ∈ M,1≤ x) (hle3 : ∀ x ∈ M,x≤ 3) :
   M=Multiset.replicate (M.count 3) 3+Multiset.replicate (M.count 2) 2 +
     Multiset.replicate (M.count 1) 1 ∧
   M.card=M.count 3+M.count 2+M.count 1 ∧
   M.sum=3 * M.count 3+2 * M.count 2+M.count 1:=by
 have heq:M=Multiset.replicate (M.count 3) 3+Multiset.replicate (M.count 2) 2 +
     Multiset.replicate (M.count 1) 1:=by
   ext x
   by_cases h1:x=1
   · subst h1;simp [count_add,count_replicate]
   · by_cases h2:x=2
     · subst h2;simp [count_add,count_replicate]
     · by_cases h3:x=3
       · subst h3;simp [count_add,count_replicate]
       · simp only [count_add,count_replicate,Ne.symm h1,Ne.symm h2,Ne.symm h3,
           ↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun hm => by
           have:=hpos x hm;have:=hle3 x hm;omega)
 refine ⟨heq,?_,?_⟩
 · conv_lhs => rw [heq]
   simp [card_add,card_replicate]
 · conv_lhs => rw [heq]
   simp [sum_add,sum_replicate];omega

private lemma _bT {M:Multiset ℕ}
   (hpos : ∀ x ∈ M,1≤ x) (hle3 : ∀ x ∈ M,x≤ 3) :
   (M.filter (3≤ ·)).card=M.count 3:=by
 have hdec:=_aH hpos hle3
 have hf:M.filter (3≤ ·)=Multiset.replicate (M.count 3) 3:=by
   conv_lhs => rw [hdec.1]
   simp only [Multiset.filter_add]
   have h1:(Multiset.replicate (M.count 1) 1).filter (3≤ ·)=0:=by
     rw [Multiset.filter_eq_nil];intro x hx;rw [mem_replicate] at hx;omega
   have h2:(Multiset.replicate (M.count 2) 2).filter (3≤ ·)=0:=by
     rw [Multiset.filter_eq_nil];intro x hx;rw [mem_replicate] at hx;omega
   have h3:(Multiset.replicate (M.count 3) 3).filter (3≤ ·)=Multiset.replicate (M.count 3) 3 :=
     Multiset.filter_eq_self.mpr (fun x hx => by rw [mem_replicate] at hx;omega)
   rw [h1,h2,h3,add_zero,add_zero]
 rw [hf,card_replicate]

private lemma _ci {d : ℕ} {a b c:Multiset ℕ}
   (ha:Branch d a)
   (hrh:a.card+b.card+c.card+2 * 1=d+2)
   (hboth1:(1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c))
   (har3:(a.filter (3≤ ·)).card=1)
   (ha2:a.count 2=2) :
   ∃ f s : ℕ,3≤ f ∧
     a=f::ₘ2::ₘ2::ₘMultiset.replicate s 1 ∧
     f+4+s=d∧b.card+c.card=f+1 ∧
     ((1≤ s∧1 ∈ b)∨(1≤ s∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)):=by
 have ha_pos : ∀ x ∈ a,1≤ x:=fun x hx => ha.1 x hx;have ha_sum:a.sum=d:=ha.2.1;obtain ⟨f,hf_eq⟩:=card_eq_one.mp har3
 have hf_mem:f ∈ a.filter (3≤ ·):=by rw [hf_eq];simp
 obtain ⟨hfa,hf3⟩:=Multiset.mem_filter.mp hf_mem;have ha_cons:f::ₘa.erase f=a:=cons_erase hfa
 have ha_er_r3:((a.erase f).filter (3≤ ·)).card=0:=by
   have h1:a.filter (3≤ ·)=f::ₘ(a.erase f).filter (3≤ ·):=by
     conv_lhs => rw [← ha_cons]
     exact filter_cons_of_pos _ hf3
   have h2:=congrArg Multiset.card h1;rw [card_cons] at h2;omega
 have ha_er_eq:a.erase f=Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1:=by
   have h0:(a.erase f).filter (3≤ ·)=0:=card_eq_zero.mp ha_er_r3
   ext x
   by_cases hx1:x=1
   · subst hx1
     rw [Multiset.count_erase_of_ne (by omega:(1 : ℕ)≠ f)]
     simp [count_add,count_replicate]
   · by_cases hx2:x=2
     · subst hx2
       rw [Multiset.count_erase_of_ne (by omega:(2 : ℕ)≠ f)]
       simp [count_add,count_replicate]
     · simp only [count_add,count_replicate,Ne.symm hx1,Ne.symm hx2,
         ↓reduceIte,add_zero]
       apply count_eq_zero.mpr;intro hx;have hpos:=ha_pos x (mem_of_mem_erase hx)
       have hxf:x ∈ (a.erase f).filter (3≤ ·):=Multiset.mem_filter.mpr ⟨hx,by omega⟩
       rw [h0] at hxf;exact Multiset.notMem_zero x hxf
 set s:=a.count 1
 have ha_eq:a=f::ₘ2::ₘ2::ₘMultiset.replicate s 1:=by
   conv_lhs => rw [← ha_cons,ha_er_eq,ha2]
   have hrep2:Multiset.replicate 2 2=(2::ₘ2::ₘ(0:Multiset ℕ)):=rfl;rw [hrep2];simp only [← singleton_add];abel
 have hda:f+4+s=d:=by
   have h:=ha_sum;rw [ha_eq,sum_cons,sum_cons,sum_cons,sum_replicate] at h;simp only [smul_eq_mul,mul_one] at h;omega
 have ha_card:a.card=3+s:=by
   rw [ha_eq,card_cons,card_cons,card_cons,card_replicate];omega
 have hboth1':(1≤ s∧1 ∈ b)∨(1≤ s∧1 ∈ c)∨(1 ∈ b∧1 ∈ c):=by
   rcases hboth1 with ⟨h1a,h1b⟩ | ⟨h1a,h1c⟩ | hbc
   · exact Or.inl ⟨count_pos.mpr h1a,h1b⟩
   · exact Or.inr (Or.inl ⟨count_pos.mpr h1a,h1c⟩)
   · exact Or.inr (Or.inr hbc)
 exact ⟨f,s,hf3,ha_eq,hda,by omega,hboth1'⟩

private lemma _bs {d f s b₁ b₂ c₁ c₂ : ℕ} {b c br cr:Multiset ℕ}
   (hda:f+4+s=d)
   (hb_pos : ∀ x ∈ b,1≤ x) (hc_pos : ∀ y ∈ c,1≤ y)
   (hb_sum:b.sum=d) (hc_sum:c.sum=d)
   (hrh:b.card+c.card=f+1) (h1bc:1 ∈ b∨1 ∈ c)
   (hb_eq:b=b₁ ::ₘ b₂ ::ₘ br) (hc_eq:c=c₁ ::ₘ c₂ ::ₘ cr)
   (hb1:3≤ b₁) (hb2:3≤ b₂) (hc1:3≤ c₁) (hc2:3≤ c₂)
   (hbc1:7≤ b₁ + c₁) (hbc2:7≤ b₂ + c₂) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f::ₘ2::ₘ2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have h1rem:1 ∈ br∨1 ∈ cr:=by
   rcases h1bc with h1b | h1c
   · rw [hb_eq,mem_cons,mem_cons] at h1b
     exact Or.inl ((h1b.resolve_left (by omega)).resolve_left (by omega))
   · rw [hc_eq,mem_cons,mem_cons] at h1c
     exact Or.inr ((h1c.resolve_left (by omega)).resolve_left (by omega))
 have hcb:b.card=br.card+2:=by rw [hb_eq,card_cons,card_cons]
 have hcc:c.card=cr.card+2:=by rw [hc_eq,card_cons,card_cons]
 have hsb:b₁ + b₂ + br.sum=d:=by rw [hb_eq,sum_cons,sum_cons] at hb_sum;omega
 have hsc:c₁ + c₂ + cr.sum=d:=by rw [hc_eq,sum_cons,sum_cons] at hc_sum;omega
 have hmt:=_aX (d - 4) (w₁ := b₁ - 2) (v₁ := c₁ - 2)
   (w₂ := b₂ - 2) (v₂ := c₂ - 2) (b_rem:=br) (c_rem:=cr)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (fun x hx => hb_pos x (hb_eq ▸ mem_cons_of_mem (mem_cons_of_mem hx)))
   (fun y hy => hc_pos y (hc_eq ▸ mem_cons_of_mem (mem_cons_of_mem hy)))
   (by omega) (by omega) (by omega) h1rem
 rcases _cd (_bj hmt) with
   ⟨x,y,z,_,_,hxyz,htr,hfx,hfy,hfz,_,_,_,_,_,_⟩
 have hdim:d - 4+4=d:=by omega
 rcases _ak hdim x y z with ⟨hc_xyz,hc_tr,hc_fx,hc_fy,hc_fz,_,_,_⟩;refine ⟨_,_,_,?_,?_,?_,hc_xyz hxyz,hc_tr htr⟩
 · rw [hc_fx,hfx]
   have hcm:((b₁ - 2)::ₘ(b₂ - 2)::ₘbr).card+((c₁ - 2)::ₘ(c₂ - 2)::ₘcr).card - 1=f:=by
     simp only [card_cons];omega
   rw [hcm,show d - 4 - f=s by omega]
   simp only [← singleton_add];abel
 · rw [hc_fy,hfy,show b₁ - 2+2=b₁ by omega,show b₂ - 2+2=b₂ by omega,← hb_eq]
 · rw [hc_fz,hfz,show c₁ - 2+2=c₁ by omega,show c₂ - 2+2=c₂ by omega,← hc_eq]

private lemma _c1 {d f s b₁ v₀ : ℕ} {b c b_rem c_rem c_rem2:Multiset ℕ}
   (hd9:9≤ d) (hda:f+4+s=d)
   (hb_pos : ∀ x ∈ b,1≤ x) (hc_pos : ∀ y ∈ c,1≤ y)
   (hb_sum:b.sum=d) (hc_sum:c.sum=d)
   (hrh:b.card+c.card=f+1)
   (hb_card3:3≤ b.card) (hc_card3:3≤ c.card)
   (h1bc:1 ∈ b∨1 ∈ c)
   (hb_eq:b=b₁ ::ₘ b_rem) (hb₁7:7≤ b₁)
   (hc_eq33:c=3::ₘ3::ₘc_rem) (hc_rem_eq:c_rem=v₀ ::ₘ c_rem2) (hv₀2:2≤ v₀) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f::ₘ2::ₘ2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have h1rem:1 ∈ b_rem∨1 ∈ c_rem2:=by
   rcases h1bc with h1b | h1c
   · rw [hb_eq,mem_cons] at h1b
     exact Or.inl (h1b.resolve_left (by omega))
   · rw [hc_eq33,hc_rem_eq,mem_cons,mem_cons,mem_cons] at h1c
     exact Or.inr (((h1c.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega))
 have hcard_b:b.card=b_rem.card+1:=by rw [hb_eq,card_cons]
 have hcard_c:c.card=c_rem2.card+3:=by
   rw [hc_eq33,hc_rem_eq,card_cons,card_cons,card_cons]
 have hsum_b:b_rem.sum+b₁ = d:=by rw [hb_eq,sum_cons] at hb_sum;omega
 have hsum_c:c_rem2.sum+v₀ + 6=d:=by
   rw [hc_eq33,hc_rem_eq,sum_cons,sum_cons,sum_cons] at hc_sum;omega
 have hmt:=_ah (d - 6) (w:=b₁ - 6) (v:=v₀)
   (b_rem:=b_rem) (c_rem:=c_rem2)
   (by omega) (by omega) (by omega) (by omega)
   (fun x hx => hb_pos x (hb_eq ▸ mem_cons_of_mem hx))
   (fun y hy => hc_pos y (hc_eq33 ▸ mem_cons_of_mem (mem_cons_of_mem (hc_rem_eq ▸ mem_cons_of_mem hy))))
   (by omega) (by omega) (by omega) h1rem
 have h2s:=_c3 (by omega) hmt
 rcases _bG h2s with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hdim:d - 6+2+4=d:=by omega
 rcases _ak hdim x y z with ⟨hc_xyz,hc_tr,hc_fx,hc_fy,hc_fz,_,_,_⟩;refine ⟨_,_,_,?_,?_,?_,hc_xyz hxyz,hc_tr htr⟩
 · rw [hc_fx,hfx,show b_rem.card+c_rem2.card+3=f by omega,
     show d - 6 - (b_rem.card+c_rem2.card+1)=s by omega]
   simp only [← singleton_add];abel
 · rw [hc_fy,hfy,show b₁ - 6+2+4=b₁ by omega,← hb_eq]
 · rw [hc_fz,hfz,hc_eq33,hc_rem_eq]

private lemma _c8 {d f s b₁ : ℕ} {b c b_rem c_rem:Multiset ℕ}
   (hf3:3≤ f) (hda:f+4+s=d)
   (hb_pos : ∀ x ∈ b,1≤ x) (hc_pos : ∀ y ∈ c,1≤ y)
   (hb_sum:b.sum=d) (hc_sum:c.sum=d)
   (hrh:b.card+c.card=f+1)
   (hb_eq:b=b₁ ::ₘ b_rem) (hb₁4:4≤ b₁)
   (h1b:1 ∈ b) (hc_eq33:c=3::ₘ3::ₘc_rem) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f::ₘ2::ₘ2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have h1br:1 ∈ b_rem:=by
   rw [hb_eq,mem_cons] at h1b
   exact h1b.resolve_left (by omega)
 obtain ⟨b_rem2,hb_rem_eq⟩:=exists_cons_of_mem h1br
 have hcard_b:b.card=b_rem2.card+2:=by
   rw [hb_eq,hb_rem_eq,card_cons,card_cons]
 have hcard_c:c.card=c_rem.card+2:=by
   rw [hc_eq33,card_cons,card_cons]
 have hsum_b:b_rem2.sum+b₁ + 1=d:=by
   rw [hb_eq,hb_rem_eq,sum_cons,sum_cons] at hb_sum;omega
 have hsum_c:c_rem.sum+6=d:=by
   rw [hc_eq33,sum_cons,sum_cons] at hc_sum;omega
 have hr1e:=_bE (d:=d - 4) (h:=1) (f:=f) (w:=b₁ - 3) (v:=2)
   (br:=b_rem2) (cr:=c_rem)
   le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
   (fun x hx => hb_pos x (hb_eq ▸ mem_cons_of_mem (hb_rem_eq ▸ mem_cons_of_mem hx)))
   (fun y hy => hc_pos y (hc_eq33 ▸ mem_cons_of_mem (mem_cons_of_mem hy)))
   (by omega) (by omega) (by simp only [card_cons];omega)
 rcases _cE hr1e with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hdim:d - 4+4=d:=by omega
 rcases _ak hdim x y z with ⟨hc_xyz,hc_tr,hc_fx,hc_fy,hc_fz,_,_,_⟩;refine ⟨_,_,_,?_,?_,?_,hc_xyz hxyz,hc_tr htr⟩
 · rw [hc_fx,hfx,show d - 4 - f=s by omega]
 · rw [hc_fy,hfy,show b₁ - 3+3=b₁ by omega,← hb_rem_eq,← hb_eq]
 · rw [hc_fz,hfz,← hc_eq33]

private lemma _c9 {d f s b₁ : ℕ} {b c b_rem c_rem:Multiset ℕ}
   (hf3:3≤ f) (hda:f+4+s=d)
   (hb_pos : ∀ x ∈ b,1≤ x) (hc_pos : ∀ y ∈ c,1≤ y)
   (hb_sum:b.sum=d) (hc_sum:c.sum=d)
   (hrh:b.card+c.card=f+1)
   (hrb3:2≤ (b.filter (3≤ ·)).card)
   (hboth1:(1≤ s∧1 ∈ b)∨(1≤ s∧1 ∈ c)∨(1 ∈ b∧1 ∈ c))
   (hb_eq:b=b₁ ::ₘ b_rem) (hb₁4:4≤ b₁)
   (h1b:1 ∉ b) (hc_eq33:c=3::ₘ3::ₘc_rem) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f::ₘ2::ₘ2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hs1:1≤ s:=by
   rcases hboth1 with ⟨_,h⟩ | ⟨hs,_⟩ | ⟨h,_⟩
   · exact absurd h h1b
   · exact hs
   · exact absurd h h1b
 have h1c:1 ∈ c:=by
   rcases hboth1 with ⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩
   · exact absurd h h1b
   · exact h
   · exact absurd h h1b
 have hb_rem_ge3 : ∃ b₂ ∈ b_rem,3≤ b₂ := by
   have hf3':(b.filter (3≤ ·)).card=(b_rem.filter (3≤ ·)).card+1:=by
     rw [hb_eq,filter_cons_of_pos _ (by omega),card_cons]
   have hne:b_rem.filter (3≤ ·)≠ 0:=card_pos.mp (by omega)
   rcases exists_mem_of_ne_zero hne with ⟨b₂,hb₂f⟩;exact ⟨b₂,(Multiset.mem_filter.mp hb₂f).1,(Multiset.mem_filter.mp hb₂f).2⟩
 rcases hb_rem_ge3 with ⟨b₂,hb₂m,hb₂3⟩;obtain ⟨b_rem2,hb_rem_eq⟩:=exists_cons_of_mem hb₂m
 by_cases hb₂_eq3:b₂ = 3
 · subst hb₂_eq3
   have hcard_b:b.card=b_rem2.card+2:=by
     rw [hb_eq,hb_rem_eq,card_cons,card_cons]
   have hcard_c:c.card=c_rem.card+2:=by
     rw [hc_eq33,card_cons,card_cons]
   have hsum_b:b_rem2.sum+b₁ + 3=d:=by
     rw [hb_eq,hb_rem_eq,sum_cons,sum_cons] at hb_sum;omega
   have hsum_c:c_rem.sum+6=d:=by
     rw [hc_eq33,sum_cons,sum_cons] at hc_sum;omega
   have hr1e:=_bE (d:=d - 5) (h:=1) (f:=f) (w:=b₁ - 2) (v:=1)
     (br:=b_rem2) (cr:=c_rem)
     le_rfl (by omega) (by omega) (by omega) le_rfl (by omega)
     (fun x hx => hb_pos x (hb_eq ▸ mem_cons_of_mem (hb_rem_eq ▸ mem_cons_of_mem hx)))
     (fun y hy => hc_pos y (hc_eq33 ▸ mem_cons_of_mem (mem_cons_of_mem hy)))
     (by omega) (by omega) (by simp only [card_cons];omega)
   rcases _cF hr1e with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   have hdim:d - 5+5=d:=by omega
   rcases _ak hdim x y z with ⟨hc_xyz,hc_tr,hc_fx,hc_fy,hc_fz,_,_,_⟩;refine ⟨_,_,_,?_,?_,?_,hc_xyz hxyz,hc_tr htr⟩
   · rw [hc_fx,hfx]
     have hrep:1::ₘMultiset.replicate (d - 5 - f) 1=Multiset.replicate s 1:=by
       rw [show s=(d - 5 - f)+1 by omega,replicate_succ]
     rw [hrep]
   · rw [hc_fy,hfy,show b₁ - 2+2=b₁ by omega,← hb_rem_eq,← hb_eq]
   · rw [hc_fz,hfz,← hc_eq33]
 · exact _bs hda hb_pos hc_pos hb_sum hc_sum hrh (Or.inr h1c)
     (by rw [hb_eq,hb_rem_eq]) hc_eq33 (by omega) (by omega) le_rfl le_rfl
     (by omega) (by omega)

private lemma _bk {d f s : ℕ} {X Y:Multiset ℕ}
   (hd9:9≤ d) (hda:f+4+s=d)
   (hXp : ∀ x ∈ X,1≤ x) (hYp : ∀ y ∈ Y,1≤ y)
   (hXl : ∀ x ∈ X,x≤ 3) (hYl : ∀ y ∈ Y,y≤ 3)
   (hXs:X.sum=d) (hYs:Y.sum=d) (hXYc:X.card+Y.card=f+1)
   (hX3:X.count 3=2) (hY3:4≤ Y.count 3) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f::ₘ2::ₘ2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Y∧fullCycleType z=X ∧
     x * y * z=1∧Transitive x y z:=by
 have hXd:=_aH hXp hXl;have hYd:=_aH hYp hYl
 have hX2:2≤ X.count 2:=by
   have:=hXd.2.1;have:=hXd.2.2;have:=hYd.2.1;have:=hYd.2.2;omega
 have hf7:7≤ f:=by
   have:=hXd.2.1;have:=hXd.2.2;have:=hYd.2.1;have:=hYd.2.2;omega
 rcases _j (m:=Y) (v:=3) (k:=3) (by omega) with ⟨Yr,hYr⟩
 have hrep3:Multiset.replicate 3 3=(3::ₘ3::ₘ3::ₘ(0:Multiset ℕ)):=rfl;rw [hrep3,cons_add,cons_add,cons_add,zero_add] at hYr
 have h3X:3 ∈ X:=count_pos.mp (by omega)
 obtain ⟨X1,hX1⟩:=exists_cons_of_mem h3X
 have hX1_cnt2:2≤ X1.count 2:=by
   have h:=congrArg (Multiset.count 2) hX1
   rw [count_cons_of_ne (by decide)] at h;omega
 rcases _j (m:=X1) (v:=2) (k:=2) hX1_cnt2 with ⟨Xr,hXr⟩;have hrep2:Multiset.replicate 2 2=(2::ₘ2::ₘ(0:Multiset ℕ)):=rfl;rw [hrep2,cons_add,cons_add,zero_add] at hXr
 have hX_eq:X=3::ₘ2::ₘ2::ₘXr:=by rw [hX1,hXr]
 have hXr_ne:Xr≠ 0:=by
   intro h0;subst h0
   have hsum7:X.sum=7:=by rw [hX_eq];simp
   omega
 have hcard_Y:Y.card=Yr.card+3:=by
   rw [hYr,card_cons,card_cons,card_cons]
 have hcard_X:X.card=Xr.card+3:=by
   rw [hX_eq,card_cons,card_cons,card_cons]
 have hsum_Y:Yr.sum+9=d:=by
   rw [hYr,sum_cons,sum_cons,sum_cons] at hYs;omega
 have hsum_X:Xr.sum+7=d:=by
   rw [hX_eq,sum_cons,sum_cons,sum_cons] at hXs;omega
 have hr1:=_ae 1 (d:=d - 7) (f:=f - 3) (b:=2::ₘYr) (c:=Xr)
   le_rfl (by omega) (by omega) (by simp) hXr_ne
   (fun x hx => (mem_cons.mp hx).elim (fun h => by omega)
     (fun hx' => hYp x (hYr.symm ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem hx')))))
   (fun y hy => hXp y (hX_eq.symm ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem hy))))
   (by rw [sum_cons];omega) (by omega) (by rw [card_cons];omega)
 rcases _ct (by omega) hr1 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hdim:d - 7+7=d:=by omega
 rcases _ak hdim x y z with ⟨hc_xyz,hc_tr,hc_fx,hc_fy,hc_fz,_,_,_⟩;refine ⟨_,_,_,?_,?_,?_,hc_xyz hxyz,hc_tr htr⟩
 · rw [hc_fx,hfx,show f - 3+3=f by omega,show d - 7 - (f - 3)=s by omega]
 · rw [hc_fy,hfy,hYr]
 · rw [hc_fz,hfz,← hX_eq]

private lemma _bN {d f s : ℕ} {b c:Multiset ℕ}
   (hda:f+4+s=d)
   (hb_pos : ∀ x ∈ b,1≤ x) (hc_pos : ∀ y ∈ c,1≤ y)
   (hb_sum:b.sum=d) (hc_sum:c.sum=d) (hrh:b.card+c.card=f+1)
   (hb3:3≤ b.count 3) (hc3:3≤ c.count 3) (h1b:1 ∈ b) (h1c:1 ∈ c) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f::ₘ2::ₘ2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 obtain ⟨b1,hb1⟩:=exists_cons_of_mem h1b;obtain ⟨c1,hc1⟩:=exists_cons_of_mem h1c
 have hb1_c3:3≤ b1.count 3:=by
   have h:=congrArg (Multiset.count 3) hb1
   rw [count_cons_of_ne (by decide)] at h;omega
 have hc1_c3:3≤ c1.count 3:=by
   have h:=congrArg (Multiset.count 3) hc1
   rw [count_cons_of_ne (by decide)] at h;omega
 rcases _j (m:=b1) (v:=3) (k:=3) hb1_c3 with ⟨br',hbr'⟩;rcases _j (m:=c1) (v:=3) (k:=3) hc1_c3 with ⟨cr',hcr'⟩;have hrep3:Multiset.replicate 3 3=(3::ₘ3::ₘ3::ₘ(0:Multiset ℕ)):=rfl;rw [hrep3,cons_add,cons_add,cons_add,zero_add] at hbr' hcr'
 have hb_eq:b=3::ₘ3::ₘ3::ₘ1::ₘbr':=by
   rw [hb1,hbr'];simp only [← singleton_add];abel
 have hc_eq:c=3::ₘ3::ₘ3::ₘ1::ₘcr':=by
   rw [hc1,hcr'];simp only [← singleton_add];abel
 have hcard_b:b.card=br'.card+4:=by
   rw [hb_eq,card_cons,card_cons,card_cons,card_cons]
 have hcard_c:c.card=cr'.card+4:=by
   rw [hc_eq,card_cons,card_cons,card_cons,card_cons]
 have hsum_b:br'.sum+10=d:=by
   rw [hb_eq,sum_cons,sum_cons,sum_cons,sum_cons] at hb_sum;omega
 have hsum_c:cr'.sum+10=d:=by
   rw [hc_eq,sum_cons,sum_cons,sum_cons,sum_cons] at hc_sum;omega
 have hmt:=_aX (d - 6) (w₁ := 2) (v₁ := 1) (w₂ := 1) (v₂ := 2)
   (b_rem:=1::ₘbr') (c_rem:=1::ₘcr')
   (by omega) le_rfl le_rfl (by omega) (by omega) (by omega)
   (fun x hx => (mem_cons.mp hx).elim (fun h => by omega)
     (fun hx' => hb_pos x (hb_eq.symm ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem hx'))))))
   (fun y hy => (mem_cons.mp hy).elim (fun h => by omega)
     (fun hy' => hc_pos y (hc_eq.symm ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem hy'))))))
   (by rw [sum_cons];omega) (by rw [sum_cons];omega)
   (by simp only [card_cons];omega) (Or.inl (mem_cons_self 1 br'))
 have hl:=_bn (by omega) hmt
 rcases _bM hl with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hdim:d - 6+2+4=d:=by omega
 rcases _ak hdim x y z with ⟨hc_xyz,hc_tr,hc_fx,hc_fy,hc_fz,_,_,_⟩;refine ⟨_,_,_,?_,?_,?_,hc_xyz hxyz,hc_tr htr⟩
 · rw [hc_fx,hfx,show br'.card+cr'.card+7=f by omega,
     show d - 6 - (br'.card+cr'.card+5)=s by omega]
   simp only [← singleton_add];abel
 · rw [hc_fy,hfy,hb_eq];simp only [← singleton_add];abel
 · rw [hc_fz,hfz,hc_eq];simp only [← singleton_add];abel

private lemma _bl {d f s : ℕ} {X Y:Multiset ℕ}
   (hda:f+4+s=d)
   (hXp : ∀ x ∈ X,1≤ x) (hYp : ∀ y ∈ Y,1≤ y)
   (hXl : ∀ x ∈ X,x≤ 3) (hYl : ∀ y ∈ Y,y≤ 3)
   (hXs:X.sum=d) (hYs:Y.sum=d) (hXYc:X.card+Y.card=f+1)
   (hX3:3≤ X.count 3) (hY3:3≤ Y.count 3) (h1nX:1 ∉ X) (h1Y:1 ∈ Y) (hs1:1≤ s) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f::ₘ2::ₘ2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=X∧fullCycleType z=Y ∧
     x * y * z=1∧Transitive x y z:=by
 have hXd:=_aH hXp hXl;have hYd:=_aH hYp hYl;have hX1_0:X.count 1=0:=count_eq_zero.mpr h1nX;have hY1_1:1≤ Y.count 1:=count_pos.mpr h1Y;rcases _j (m:=X) (v:=3) (k:=3) hX3 with ⟨Xr,hXr⟩;have hrep3:Multiset.replicate 3 3=(3::ₘ3::ₘ3::ₘ(0:Multiset ℕ)):=rfl;rw [hrep3,cons_add,cons_add,cons_add,zero_add] at hXr
 have hXr_ne:Xr≠ 0:=by
   intro h0;subst h0
   have hX9:X.sum=9:=by rw [hXr];simp
   have:=hYd.2.2;omega
 rcases exists_mem_of_ne_zero hXr_ne with ⟨x₀,hx₀m⟩
 have hx₀_ge2:2≤ x₀ := by
   have hx₀X:x₀ ∈ X:=hXr.symm ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem hx₀m));have h1:=hXp x₀ hx₀X;have hne1:x₀ ≠ 1:=fun h => h1nX (h ▸ hx₀X);omega
 obtain ⟨Xr',hXr'⟩:=exists_cons_of_mem hx₀m
 have hX_eq:X=x₀ ::ₘ 3::ₘ3::ₘ3::ₘXr':=by
   rw [hXr,hXr'];simp only [← singleton_add];abel
 obtain ⟨Y1,hY1⟩:=exists_cons_of_mem h1Y
 have hY1_c3:3≤ Y1.count 3:=by
   have h:=congrArg (Multiset.count 3) hY1
   rw [count_cons_of_ne (by decide)] at h;omega
 rcases _j (m:=Y1) (v:=3) (k:=3) hY1_c3 with ⟨Yr,hYr⟩;rw [hrep3,cons_add,cons_add,cons_add,zero_add] at hYr
 have hY_eq:Y=3::ₘ3::ₘ3::ₘ1::ₘYr:=by
   rw [hY1,hYr];simp only [← singleton_add];abel
 have hYr_ne:Yr≠ 0:=by
   intro h0;subst h0
   have hY10:Y.sum=10:=by rw [hY_eq];simp
   have:=hXd.2.2;omega
 have hcard_X:X.card=Xr'.card+4:=by
   rw [hX_eq,card_cons,card_cons,card_cons,card_cons]
 have hcard_Y:Y.card=Yr.card+4:=by
   rw [hY_eq,card_cons,card_cons,card_cons,card_cons]
 have hsum_X:Xr'.sum+x₀ + 9=d:=by
   rw [hX_eq,sum_cons,sum_cons,sum_cons,sum_cons] at hXs;omega
 have hsum_Y:Yr.sum+10=d:=by
   rw [hY_eq,sum_cons,sum_cons,sum_cons,sum_cons] at hYs;omega
 have hf8:8≤ f:=by
   have:1≤ Yr.card:=card_pos.mpr hYr_ne;omega
 have hr1:=_ae 1 (d:=d - 10) (f:=f - 5) (b:=(x₀ - 1)::ₘXr') (c:=Yr)
   le_rfl (by omega) (by omega) (by simp) hYr_ne
   (fun x hx => (mem_cons.mp hx).elim (fun h => by omega)
     (fun hx' => hXp x (hX_eq.symm ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem hx'))))))
   (fun y hy => hYp y (hY_eq.symm ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem hy)))))
   (by rw [sum_cons];omega) (by omega) (by rw [card_cons];omega)
 rcases _cs (by omega) hr1 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hdim:d - 10+10=d:=by omega
 rcases _ak hdim x y z with ⟨hc_xyz,hc_tr,hc_fx,hc_fy,hc_fz,_,_,_⟩;refine ⟨_,_,_,?_,?_,?_,hc_xyz hxyz,hc_tr htr⟩
 · rw [hc_fx,hfx,show f - 5+5=f by omega]
   have hrep:1::ₘMultiset.replicate (d - 10 - (f - 5)) 1=Multiset.replicate s 1:=by
     rw [show s=(d - 10 - (f - 5))+1 by omega,replicate_succ]
   rw [hrep]
 · rw [hc_fy,hfy,show x₀ - 1+1=x₀ by omega,← hX_eq]
 · rw [hc_fz,hfz,← hY_eq]

private lemma _bm {d f s : ℕ} {b c:Multiset ℕ}
   (hd9:9≤ d) (hf3:3≤ f) (hda:f+4+s=d)
   (hb_pos : ∀ x ∈ b,1≤ x) (hc_pos : ∀ y ∈ c,1≤ y)
   (hb_sum:b.sum=d) (hc_sum:c.sum=d)
   (hrh:b.card+c.card=f+1)
   (hrb2:3≤ (b.filter (2≤ ·)).card) (hrc2:3≤ (c.filter (2≤ ·)).card)
   (hrb3:2≤ (b.filter (3≤ ·)).card) (hrc3:2≤ (c.filter (3≤ ·)).card)
   (hboth1:(1≤ s∧1 ∈ b)∨(1≤ s∧1 ∈ c)∨(1 ∈ b∧1 ∈ c))
   (hc_le3 : ∀ y ∈ c,y≤ 3) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f::ₘ2::ₘ2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have h1bc:1 ∈ b∨1 ∈ c:=by
   rcases hboth1 with ⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩ <;> [exact Or.inl h;exact Or.inr h;exact Or.inl h]
 have hb_card3:3≤ b.card:=le_trans hrb2 (Multiset.card_le_card (Multiset.filter_le _ _));have hc_card3:3≤ c.card:=le_trans hrc2 (Multiset.card_le_card (Multiset.filter_le _ _))
 have hc_cnt3:2≤ c.count 3:=by rw [← _bT hc_pos hc_le3];exact hrc3
 obtain ⟨c_rem,hc_eq33⟩ : ∃ c_rem:Multiset ℕ,c=3::ₘ3::ₘc_rem:=by
   rcases _j (m:=c) (v:=3) (k:=2) hc_cnt3 with ⟨cr,hcr⟩;have hrep:Multiset.replicate 2 3=(3::ₘ3::ₘ(0:Multiset ℕ)):=rfl;rw [hrep,cons_add,cons_add,zero_add] at hcr;exact ⟨cr,hcr⟩
 by_cases hb7 : ∃ b₁ ∈ b,7≤ b₁
 · rcases hb7 with ⟨b₁,hb₁m,hb₁7⟩;obtain ⟨b_rem,hb_eq⟩:=exists_cons_of_mem hb₁m
   have hc_rem_ge2 : ∃ v₀ ∈ c_rem,2≤ v₀ := by
     have hf2:(c.filter (2≤ ·)).card=(c_rem.filter (2≤ ·)).card+2:=by
       rw [hc_eq33,filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),
         card_cons,card_cons]
     have hne:c_rem.filter (2≤ ·)≠ 0:=card_pos.mp (by omega)
     rcases exists_mem_of_ne_zero hne with ⟨v₀,hv₀⟩;exact ⟨v₀,(Multiset.mem_filter.mp hv₀).1,(Multiset.mem_filter.mp hv₀).2⟩
   rcases hc_rem_ge2 with ⟨v₀,hv₀m,hv₀2⟩;obtain ⟨c_rem2,hc_rem_eq⟩:=exists_cons_of_mem hv₀m
   exact _c1 hd9 hda hb_pos hc_pos hb_sum hc_sum hrh
     hb_card3 hc_card3 h1bc hb_eq hb₁7 hc_eq33 hc_rem_eq hv₀2
 · by_cases hb4 : ∃ b₁ ∈ b,4≤ b₁
   · rcases hb4 with ⟨b₁,hb₁m,hb₁4⟩;obtain ⟨b_rem,hb_eq⟩:=exists_cons_of_mem hb₁m
     by_cases h1b:1 ∈ b
     · exact _c8 hf3 hda hb_pos hc_pos hb_sum hc_sum hrh hb_eq hb₁4 h1b hc_eq33
     · exact _c9 hf3 hda hb_pos hc_pos hb_sum hc_sum hrh hrb3 hboth1 hb_eq hb₁4 h1b hc_eq33
   · push Not at hb4
     have hb_le3 : ∀ x ∈ b,x≤ 3:=fun x hx => by have:=hb4 x hx;omega
     have hb_dec:=_aH hb_pos hb_le3;have hc_dec:=_aH hc_pos hc_le3
     have hb_cnt3:2≤ b.count 3:=by rw [← _bT hb_pos hb_le3];exact hrb3
     have hcnt3_sum:6+2 * s≤ b.count 3+c.count 3:=by
       have:=hb_dec.2.1;have:=hb_dec.2.2;have:=hc_dec.2.1;have:=hc_dec.2.2;omega
     by_cases hb3_2:b.count 3=2
     · exact _aI (_bk hd9 hda hb_pos hc_pos hb_le3 hc_le3
         hb_sum hc_sum hrh hb3_2 (by omega))
     · by_cases hc3_2:c.count 3=2
       · exact _bk hd9 hda hc_pos hb_pos hc_le3 hb_le3
           hc_sum hb_sum (by omega) hc3_2 (by omega)
       · have hb3_ge3:3≤ b.count 3:=by omega
         have hc3_ge3:3≤ c.count 3:=by omega
         by_cases h1bc_both:1 ∈ b∧1 ∈ c
         · exact _bN hda hb_pos hc_pos hb_sum hc_sum hrh
             hb3_ge3 hc3_ge3 h1bc_both.1 h1bc_both.2
         · rcases hboth1 with ⟨hs1,h1b⟩ | ⟨hs1,h1c⟩ | hboth
           · exact _aI (_bl hda hc_pos hb_pos hc_le3 hb_le3
               hc_sum hb_sum (by omega) hc3_ge3 hb3_ge3 (fun h => h1bc_both ⟨h1b,h⟩) h1b hs1)
           · exact _bl hda hb_pos hc_pos hb_le3 hc_le3
               hb_sum hc_sum hrh hb3_ge3 hc3_ge3 (fun h => h1bc_both ⟨h,h1c⟩) h1c hs1
           · exact absurd hboth h1bc_both

private lemma _cj {d : ℕ} {a b c:Multiset ℕ}
   (hd9:9≤ d)
   (ha:Branch d a) (hb:Branch d b) (hc:Branch d c)
   (hrh:a.card+b.card+c.card+2 * 1=d+2)
   (hrb2:3≤ (b.filter (2≤ ·)).card) (hrc2:3≤ (c.filter (2≤ ·)).card)
   (hboth1:(1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c))
   (har3:(a.filter (3≤ ·)).card=1)
   (ha2:a.count 2=2)
   (hbr3:2≤ (b.filter (3≤ ·)).card) (hcr3:2≤ (c.filter (3≤ ·)).card) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_pos : ∀ x ∈ b,1≤ x:=fun x hx => hb.1 x hx;have hc_pos : ∀ y ∈ c,1≤ y:=fun y hy => hc.1 y hy;have hb_sum:b.sum=d:=hb.2.1;have hc_sum:c.sum=d:=hc.2.1;rcases _ci ha hrh hboth1 har3 ha2 with ⟨f,s,hf3,ha_eq,hda,hrh',hboth1'⟩
 have h1bc:1 ∈ b∨1 ∈ c:=by
   rcases hboth1' with ⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩ <;> [exact Or.inl h;exact Or.inr h;exact Or.inl h]
 by_cases h4b : ∃ b₁ ∈ b,4≤ b₁
 · by_cases h4c : ∃ c₁ ∈ c,4≤ c₁
   · rcases h4b with ⟨b₁,hb₁m,hb₁4⟩;rcases h4c with ⟨c₁,hc₁m,hc₁4⟩;obtain ⟨b_er,hb_er⟩:=exists_cons_of_mem hb₁m;obtain ⟨c_er,hc_er⟩:=exists_cons_of_mem hc₁m
     have hb2_ex : ∃ b₂ ∈ b_er,3≤ b₂ := by
       have h1:(b.filter (3≤ ·)).card=(b_er.filter (3≤ ·)).card+1:=by
         rw [hb_er,filter_cons_of_pos _ (by omega),card_cons]
       have hne:b_er.filter (3≤ ·)≠ 0:=card_pos.mp (by omega)
       rcases exists_mem_of_ne_zero hne with ⟨b₂,hb₂⟩;exact ⟨b₂,(Multiset.mem_filter.mp hb₂).1,(Multiset.mem_filter.mp hb₂).2⟩
     have hc2_ex : ∃ c₂ ∈ c_er,3≤ c₂ := by
       have h1:(c.filter (3≤ ·)).card=(c_er.filter (3≤ ·)).card+1:=by
         rw [hc_er,filter_cons_of_pos _ (by omega),card_cons]
       have hne:c_er.filter (3≤ ·)≠ 0:=card_pos.mp (by omega)
       rcases exists_mem_of_ne_zero hne with ⟨c₂,hc₂⟩;exact ⟨c₂,(Multiset.mem_filter.mp hc₂).1,(Multiset.mem_filter.mp hc₂).2⟩
     rcases hb2_ex with ⟨b₂,hb₂m,hb₂3⟩;rcases hc2_ex with ⟨c₂,hc₂m,hc₂3⟩;obtain ⟨br,hbr⟩:=exists_cons_of_mem hb₂m;obtain ⟨cr,hcr⟩:=exists_cons_of_mem hc₂m
     have hb_eq:b=b₁ ::ₘ b₂ ::ₘ br:=by rw [hb_er,hbr]
     have hc_eq:c=c₂ ::ₘ c₁ ::ₘ cr:=by rw [hc_er,hcr,cons_swap]
     rcases _bs hda hb_pos hc_pos hb_sum hc_sum hrh' h1bc
       hb_eq hc_eq (by omega) hb₂3 hc₂3 (by omega) (by omega) (by omega) with
       ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     exact ⟨x,y,z,hfx.trans ha_eq.symm,hfy,hfz,hxyz,htr⟩
   · push Not at h4c
     have hc_le3 : ∀ y ∈ c,y≤ 3:=fun y hy => by have:=h4c y hy;omega
     rcases _bm hd9 hf3 hda hb_pos hc_pos hb_sum hc_sum hrh'
       hrb2 hrc2 hbr3 hcr3 hboth1' hc_le3 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     exact ⟨x,y,z,hfx.trans ha_eq.symm,hfy,hfz,hxyz,htr⟩
 · push Not at h4b
   have hb_le3 : ∀ x ∈ b,x≤ 3:=fun x hx => by have:=h4b x hx;omega
   have hboth1_s:(1≤ s∧1 ∈ c)∨(1≤ s∧1 ∈ b)∨(1 ∈ c∧1 ∈ b):=by
     rcases hboth1' with h | h | ⟨h1,h2⟩
     · exact Or.inr (Or.inl h)
     · exact Or.inl h
     · exact Or.inr (Or.inr ⟨h2,h1⟩)
   rcases _bm hd9 hf3 hda hc_pos hb_pos hc_sum hb_sum (by omega)
     hrc2 hrb2 hcr3 hbr3 hboth1_s hb_le3 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact _aI ⟨x,y,z,hfx.trans ha_eq.symm,hfy,hfz,hxyz,htr⟩

private lemma _bp {a:Multiset ℕ}
   (hra3:3≤ (a.filter (2≤ ·)).card) (har3:(a.filter (3≤ ·)).card=1) :
   2≤ a.count 2:=by
 obtain ⟨f,hf_eq⟩:=card_eq_one.mp har3
 have hf_mem:f ∈ a.filter (3≤ ·):=by rw [hf_eq];simp
 obtain ⟨hfa,hf3⟩:=Multiset.mem_filter.mp hf_mem;have ha_cons:f::ₘa.erase f=a:=cons_erase hfa
 have hfil3:((a.erase f).filter (3≤ ·)).card=0:=by
   have h1:a.filter (3≤ ·)=f::ₘ(a.erase f).filter (3≤ ·):=by
     conv_lhs => rw [← ha_cons]
     exact filter_cons_of_pos _ hf3
   have h2:=congrArg Multiset.card h1;rw [card_cons] at h2;omega
 have hfil2_eq:(a.erase f).filter (2≤ ·)=Multiset.replicate (a.count 2) 2:=by
   have h0:(a.erase f).filter (3≤ ·)=0:=card_eq_zero.mp hfil3
   ext x
   rw [count_filter,count_replicate]
   by_cases hx2:x=2
   · subst hx2;simp only [le_refl,↓reduceIte]
     exact Multiset.count_erase_of_ne (by omega:(2 : ℕ)≠ f) a
   · simp only [Ne.symm hx2,↓reduceIte]
     split_ifs with hge2
     · apply count_eq_zero.mpr;intro hx
       have hxf:x ∈ (a.erase f).filter (3≤ ·):=Multiset.mem_filter.mpr ⟨hx,by omega⟩
       rw [h0] at hxf;exact Multiset.notMem_zero x hxf
     · rfl
 have hfil2_card:(a.filter (2≤ ·)).card=a.count 2+1:=by
   have h1:a.filter (2≤ ·)=f::ₘ(a.erase f).filter (2≤ ·):=by
     conv_lhs => rw [← ha_cons]
     exact filter_cons_of_pos _ (by omega)
   rw [h1,card_cons,hfil2_eq,card_replicate]
 omega

def H1 : Prop :=
∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
 Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
 3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
 ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
 ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
 (a.filter (3≤ ·)).card=1 →
 2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card→ h=1→ (2 ∈ b∨2 ∈ c) →
 3≤ a.count 2→ 1 ∈ a→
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
 2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card→ h=1→ (2 ∈ b∨2 ∈ c) →
 3≤ a.count 2→ 1 ∉ a→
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
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1:=by
 intro hh1 hh2 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr3 hcr3 hh1_eq h2bc hndt;have ha_ge2:2≤ a.count 2:=_bp hra3 har3
 by_cases ha2:a.count 2=2
 · exact _cj hd9 ha hb hc (by rw [hh1_eq] at hrh;exact hrh) hrb3 hrc3 hboth1 har3 ha2 hbr3 hcr3
 · have ha3:3≤ a.count 2:=by omega
   by_cases h1a:1 ∈ a
   · exact hh1 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr3 hcr3 hh1_eq h2bc ha3 h1a hndt
   · exact hh2 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr3 hcr3 hh1_eq h2bc ha3 h1a hndt

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
