import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Higher-Genus r3(a) = 1 Unconditional r3 <= 1 Linear-Path Closure & Binary-Terminal Split
-- Credit: @pokemonlover1234
--
-- Lossless 3-way reduction of higher-genus r3(a) = 1 (a = {f, 2^k, 1^s}, h >= 1, min(r) >= 3, both1, not DoubleTree).
-- Closes 100% of r3(b) <= 1 or r3(c) <= 1 unconditionally for all d and all h >= 1 via linear-path z-splitting,
-- f-cycle z-splitting, E1 peeling, lift_opB, and general non-fixed x-edge subdivision (higher_genus_r31_path_h2).
-- Splits the residual 2 <= r3(b) and 2 <= r3(c) along strictly finite 2-valued invariants (preserving not DoubleTree):
-- H1 (h = 1, 2 in b or 2 in c), H2 (h = 1, 2 notin b and 2 notin c), and H3 (2 <= h).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (card_replicate count_add count_cons count_eq_zero count_replicate count_singleton insert_eq_cons replicate_add replicate_succ sum_replicate)
open List (ext_getElem getD_cons_succ getD_cons_zero getElem_cons_succ getElem_cons_zero getElem_ofFn getElem_replicate length_cons map_cons mem_cons mem_cons_of_mem mem_cons_self ofFn pairwise_cons sum_cons)
open Finset (card_image_of_injective card_univ mem_filter mem_image mem_range mem_union mem_univ sum_add_distrib)
open Subgroup (closure_induction pow_mem subset_closure zpow_mem)
private noncomputable def _J {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)
private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_J p a).card
private lemma _y {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _J p a↔p.SameCycle a x:=by
 classical
 simp [_J]
private lemma _ci {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _J p a :=
 _y.mpr (SameCycle.refl p a)
private lemma _bx {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_J p a=_J p b:=by
 ext x
 simp only [_y];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩
private lemma _aI {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_J p a) (_J p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_y.mp ha).trans (_y.mp hb).symm)
private lemma _bW {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_J p a={a}:=by
 ext x
 simp only [_y,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩
private lemma _an {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_J p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_y,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩
private lemma _aF {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_ci p a⟩
private lemma _x {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have b:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=b.two_le_card_support;rw [← _an hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_bW h]
private lemma _aK {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_an h]
private lemma _b {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_bx h]
private lemma _cu {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have b:_J p⁻¹ a=_J p a:=by
   ext x
   simp only [_y]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,b]
private lemma _b0 {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support
private lemma _p {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x
private lemma _P {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x
private lemma _q {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩
private lemma _bl {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
private lemma _t {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (l : ¬ p.SameCycle a b) :
   ∀ x : α,(swap a b * p).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 classical
 let q:Perm α := swap a b * p
 have e : ∀ u : α,∀ n : ℕ,(∀ k < n,(p ^ k) u≠ p⁻¹ a∧(p ^ k) u≠ p⁻¹ b) →
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero => intro _;rfl
   | succ n ih =>
     intro hr;have r:(q ^ n) u=(p ^ n) u:=ih (fun k hk => hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,r]
     have s:p ((p ^ n) u)≠ a:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_P p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have t:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_P p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne s t
 have o : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have f : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find f;have hn:(p ^ n) a=y:=Nat.find_spec f
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_p p]
       have g:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min f g h2
     · intro h;apply l
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_p p]
       exact _q h1
   exact _q (by rw [e a n hr,hn])
 have i:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=o (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_p p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have v : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have f : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find f;have hn:(p ^ n) b=y:=Nat.find_spec f
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply l
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_p p]
       exact (_q h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_p p]
       have g:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min f g h2
   exact _q (by rw [e b n hr,hn])
 have d : ∀ u,(p.SameCycle a u∨p.SameCycle b u) →
     (p.SameCycle a (q u)∨p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))∨p.SameCycle b (swap a b (p u))
   by_cases h1:p u=a
   · rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   · by_cases h2:p u=b
     · rw [h2,swap_apply_right];exact Or.inl (SameCycle.refl p a)
     · rw [swap_apply_of_ne_of_ne h1 h2];rcases hu with ha | hb
       · exact Or.inl (sameCycle_apply_right.mpr ha)
       · exact Or.inr (sameCycle_apply_right.mpr hb)
 have j : ∀ n : ℕ,p.SameCycle a ((q ^ n) a)∨p.SameCycle b ((q ^ n) a):=by
   intro n
   induction n with
   | zero => exact Or.inl (SameCycle.refl p a)
   | succ n ih => rw [pow_succ',Perm.mul_apply];exact d _ ih
 intro x;constructor
 · intro hx;obtain ⟨n,hn⟩:=hx.exists_nat_pow_eq;rw [← hn];exact j n
 · intro hx;rcases hx with ha | hb
   · exact o x ha
   · exact i.trans (v x hb)
private lemma _V {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (swap a b * p).SameCycle x y↔p.SameCycle x y:=by
 have e : ∀ z,p.SameCycle x z→ (swap a b * p) z=p z:=by
   intro z hz;change swap a b (p z)=p z;apply swap_apply_of_ne_of_ne
   · intro h;exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
   · intro h;exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
 have d : ∀ k : ℕ,((swap a b * p) ^ k) x=(p ^ k) x:=by
   intro k
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact e _ (_q rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [d n] at hn;exact _q hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _q (by rw [d n,hn])
private lemma _d {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (e : ¬ p.SameCycle a b) :
   ∀ x : α,(p * swap a b).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 intro x
 have d:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [d]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle a x ↔
     (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_p p]
 rw [h1]
 have f:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_t p e (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => f.trans h,fun h => f.symm.trans h⟩
 rw [h2,_t p e (p⁻¹ x)];simp [sameCycle_symm_apply_right]
private lemma _j {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (p * swap a b).SameCycle x y↔p.SameCycle x y:=by
 have d:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [d]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle x y ↔
     (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_p p]
 rw [h1];have e : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have f : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_V p e f]
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩
private lemma _af {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (e : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have d:_J (swap a b * p) a=_J p a ∪ _J p b:=by
   ext x
   simp only [_y,mem_union];exact _t p e x
 simp only [oL,d,Finset.card_union_of_disjoint (_aI e)]
private lemma _L {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (e : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have d:_J (p * swap a b) a=_J p a ∪ _J p b:=by
   ext x
   simp only [_y,mem_union];exact _d p e x
 simp only [oL,d,Finset.card_union_of_disjoint (_aI e)]
private lemma _a3 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have d:_J (swap a b * p) x=_J p x:=by
   ext y
   simp only [_y];exact _V p ha hb
 simp [oL,d]
private lemma _r {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have d:_J (p * swap a b) x=_J p x:=by
   ext y
   simp only [_y];exact _j p ha hb
 simp [oL,d]
private def _u {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)
private lemma _a4 {m : ℕ} (p:Perm (Fin m)):_u p 0=0:=rfl
private lemma _K {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _u p i.succ=(p i).succ:=rfl
private lemma _c3 {m : ℕ}:_u (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x
private lemma _bd {m : ℕ} (p q:Perm (Fin m)):_u (p * q)=_u p * _u q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x
private lemma _ck {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _u (p ^ k)=(_u p) ^ k:=by
 induction k with
 | zero => exact _c3
 | succ k ih => rw [pow_succ,pow_succ,_bd,ih]
private lemma _s {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_u p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _ck,_K] at hk;exact _q (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _q (by rw [← _ck,_K,hk])
private lemma _m {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_u p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_a4 p);exact Fin.succ_ne_zero i this.symm
private lemma _T {m : ℕ} (p:Perm (Fin m)):oL (_u p) 0=1 :=
 (_x (_u p) 0).mpr (_a4 p)
private lemma _C {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_u p) i.succ=oL p i:=by
 have a:_J (_u p) i.succ=(_J p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_y,_m]
   · simp only [_y,mem_image,_s,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,a,card_image_of_injective _ (Fin.succ_injective m)]
private lemma _cj {m : ℕ} (p:Perm (Fin m)) :
   (_u p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_u p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_a4]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_K]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]
private lemma _a9 {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_u p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_u p * t
 have w:q 0=(p u).succ:=by simp [q,t,_K]
 have x:q u.succ=0:=by simp [q,t,_a4]
 have g : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have y:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne y (Fin.succ_ne_zero i),_K]
 have f : ∀ i:Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi:i=u
   · rw [hi];refine ⟨(2 : ℕ),?_⟩;rw [zpow_natCast,sq,Perm.mul_apply,x,w]
   · exact ⟨1,by simp [g i hi]⟩
 constructor
 · intro h
   by_contra y
   have z : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q v=0→ p.SameCycle a u)∧(∀ j:Fin m,q v=j.succ→ p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;have a2:p.SameCycle a u:=h0 rfl;rw [w]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact a2.trans ⟨1,rfl⟩⟩
     · intro _ hs;have o:p.SameCycle a i:=hs i rfl
       by_cases hi:i=u
       · rw [hi,x];exact ⟨fun _ => hi ▸ o,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · rw [g i hi]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact o.trans ⟨1,rfl⟩⟩
   have d : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q⁻¹ v=0→ p.SameCycle a u)∧(∀ j:Fin m,q⁻¹ v=j.succ→ p.SameCycle a j):=by
     have l:q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact x.symm
     have e:q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact w.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;rw [l]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     · intro _ hs;have o:p.SameCycle a i:=hs i rfl
       by_cases hi:i=p u
       · subst hi;rw [e]
         exact ⟨fun _ => o.trans ⟨-1,by simp⟩,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · have a0:p⁻¹ i≠ u:=fun heq => hi (by rw [← heq];simp)
         have r:q⁻¹ i.succ=(p⁻¹ i).succ:=by
           rw [Perm.inv_eq_iff_eq];rw [g (p⁻¹ i) a0];simp
         rw [r]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact o.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have s : ∀ n : ℤ,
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
       exact z _ ih.1 ih.2
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       exact d _ ih.1 ih.2
   exact y ((s k).2 b hk)
 · rintro ⟨k,hk⟩
   have a1 : ∀ n : ℤ,q.SameCycle a.succ ((p ^ n) a).succ:=by
     intro n
     induction n using Int.induction_on with
     | zero => simpa using SameCycle.refl q a.succ
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact ih.trans (f ((p ^ (n : ℤ)) a))
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       have hs:=f (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_p] at hs;exact ih.trans hs.symm
   have:=a1 k
   rwa [hk] at this
private lemma _az {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _u p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have d:(swap u.succ (0:Fin (m+1)) * _u p)⁻¹ = _u p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _bl,d,_a9,_bl]
private def _e {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)
private lemma _v {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _e p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_e]
private lemma _F {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _e p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_e]
private lemma _b3 {d₁ d₂ : ℕ} :
   _e (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_e]
private lemma _as {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _e (p₁ * q₁) (p₂ * q₂)=_e p₁ p₂ * _e q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_e]
private lemma _cd {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_e p₁ p₂)⁻¹ = _e p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _as,mul_inv_cancel,mul_inv_cancel,_b3])).symm
private lemma _b1 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_e p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_v,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _cd,_v,ih,zpow_add,zpow_neg_one,Perm.mul_apply]
private lemma _bt {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_e p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_F,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _cd,_F,ih,zpow_add,zpow_neg_one,Perm.mul_apply]
private lemma _h {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_e p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_b1] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_b1 p₁ p₂ k a⟩
private lemma _W {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_e p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bt] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bt p₁ p₂ k a⟩
private lemma _g {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_e p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_b1] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this
private lemma _o {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_e p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_J (_e p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_J p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_y,mem_image,_h];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_y,mem_image];constructor
     · intro b;exact absurd b (_g p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,card_image_of_injective];intro i j d;exact Sum.inl.inj (finSumFinEquiv.injective d)
private lemma _G {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_e p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_J (_e p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_J p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_y,mem_image];constructor
     · intro a;exact absurd a.symm (_g p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_y,mem_image,_W];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,card_image_of_injective];intro i j d;exact Sum.inr.inj (finSumFinEquiv.injective d)
private lemma _aO {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]
private lemma _a (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl
private lemma _ba (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_a,_a,Multiset.cons_swap]
private lemma _a0 {α : Type*} (a : α) (l:List α) :
   ((a :: l:List α):Multiset α)=a::ₘ(l:Multiset α):=rfl
private lemma _ai {L:List ℕ} {a : ℕ} (h : ∀ x ∈ L,a≤ x) :
   L.length * a≤ L.sum:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x mem_cons_self;have ht:=ih (fun y hy => h y (mem_cons_of_mem x hy));simp [Nat.succ_mul];omega
private lemma _ak {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]
private lemma _aQ {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]
private lemma _bG {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr
private lemma _B {d : ℕ} {x y z:Perm (Fin d)} (a:x * y * z=1) :
   Transitive x y z ↔ ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),g i=j:=by
 have b:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({y,z}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [Subgroup.closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · have hx:u=(y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using a)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl | rfl <;> simp)
 change (∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),g i=j)↔_;rw [b]
private lemma _Z {d : ℕ} {x y z:Perm (Fin d)} (a:x * y * z=1) :
   Transitive x y z ↔
     ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y}:Set (Perm (Fin d))),g i=j:=by
 have b:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({x,y}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [Subgroup.closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];have hz:z=(x * y)⁻¹ := eq_inv_of_mul_eq_one_right a;rw [hz]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
   · exact Subgroup.closure_mono (by
       intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg ⊢;tauto)
 simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive,b]
private lemma _aL {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,f,k⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_aQ,hx],by rw [_aQ,hz],
   by rw [_aQ,hy],?_,?_⟩
 · have h1:y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using f)
   have h2:z⁻¹ * y⁻¹ = x:=by
     have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 · intro i j;rcases k i j with ⟨g,hg,l⟩;refine ⟨g,?_,l⟩
   have e:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [Subgroup.closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   exact e hg
private lemma _M {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (s : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have af:a≠ b:=fun h => s (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have t : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_p p]
 have e : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have v : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_p p]
 have f : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have g:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => s (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have a1 : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have ag : ¬ p.SameCycle b x:=fun h => s (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [f x ag,t x hx,_p p]
 have a2 : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have ah : ¬ p.SameCycle a x:=fun h => s (h.trans hx.symm);have a8 : ¬ p.SameCycle a (p⁻¹ x):=fun h => ah (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [v x hx,e (p⁻¹ x) a8,_p p]
 have i:r.Disjoint ca:=by
   intro x
   by_cases hx:p.SameCycle a x
   · exact Or.inl (a1 x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have j:r.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle b x
   · exact Or.inl (a2 x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have a4:p=ca * cb * r:=by
   have h1:ca * cb=cb * ca:=g.commute;have h2:r * ca=ca * r:=i.commute;have h3:r * cb=cb * r:=j.commute;have h4:ca * cb⁻¹ = cb⁻¹ * ca:=g.inv_right.commute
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
 have a3:_J q a=_J p a ∪ _J p b:=by
   ext x
   simp only [_y,mem_union];exact _t p s x
 have m:q a≠ a:=by
   intro h;have a9:q.SameCycle a b:=(_t p s b).mpr (Or.inr (SameCycle.refl p b));exact af (a9.eq_of_left h)
 have w:qa.IsCycle:=isCycle_cycleOf q m
 have n:qa.support.card=oL p a+oL p b:=by
   rw [← _an m,a3,
     Finset.card_union_of_disjoint (_aI s)]
   rfl
 have k:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (a1 x ha)
     · exact Or.inr (a2 x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_t p s x).mp h))
 have a5:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have aa:r x=x:=by rcases hx with ha | hb;exact a1 x ha;exact a2 x hb
     have ab:q.SameCycle a x:=(_t p s x).mpr hx;change q x=qa (r x);rw [aa,ab.cycleOf_apply]
   · push Not at hx
     have aa:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [f x hx.2,e x hx.1]
     have ai : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_t p s (p x)).mp h with h1 | h2
       · exact hx.1 (sameCycle_apply_right.mp h1)
       · exact hx.2 (sameCycle_apply_right.mp h2)
     have a6:qa (p x)=p x:=cycleOf_apply_of_not_sameCycle ai
     have ab:q x=p x:=by
       change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
       · intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
       · intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
     change q x=qa (r x);rw [aa,a6,ab]
 have y:q.cycleType={oL p a+oL p b}+r.cycleType:=by
   rw [a5,k.cycleType_mul,w.cycleType,n]
 have z:p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by
   have l:(ca * cb).Disjoint r:=i.symm.mul_left j.symm;rw [a4,l.cycleType_mul,g.cycleType_mul]
 have a0 : ∀ u:Fin d,
     (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} ∧
     (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
   intro u
   by_cases hu:p u=u
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_x p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_aK hu;simp [hu,h1.cycleType,h2]
 have ad:=a0 a;have ae:=a0 b;have hqle:=_b0 q;have hple:=_b0 p
 have o:(if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1:q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [y];simp
   have h2:p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by
     rw [z];simp [add_assoc]
   have h3:ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=ad.2;have h4:cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=ae.2;omega
 have ac:Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← o,replicate_add,replicate_add]
   congr 1;congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [ac,y,z];have a7:({oL p a,oL p b}:Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [a7,← ad.1,← ae.1];simp only [ca,cb];abel
private lemma _n {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (e : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_ak];exact _M p e
private lemma _f {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases n:m=1
 · subst n;have j:p u=u:=Subsingleton.elim _ _;exact (_x p u).mpr j
 · have h2:2≤ m:=by omega
   have h:p.cycleType={m}:=by
     have h1 : ∀ k ∈ p.cycleType,2≤ k:=fun k hk => two_le_of_mem_cycleType hk
     have a:p.cycleType≤ fullCycleType p:=by simp [fullCycleType]
     rw [hp] at a;rcases Multiset.le_singleton.mp a with h0 | e
     · exfalso
       have hsum:(fullCycleType p).sum=m:=by rw [hp];simp
       have b:(fullCycleType p).card=1:=by rw [hp];simp
       simp only [fullCycleType,h0,zero_add,Multiset.sum_zero,Nat.sub_zero,
         card_replicate] at b
       omega
     · exact e
   have d:p.support.card=m:=by
     rw [← sum_cycleType,h];simp
   have i:p.support=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using d)
   have l:p u≠ u:=mem_support.mp (i ▸ mem_univ u)
   have f:p.IsCycle:=by
     rw [← Equiv.Perm.card_cycleType_eq_one,h];simp
   have g:_J p u=Finset.univ:=by
     ext x
     simp only [_y,mem_univ,iff_true];exact f.sameCycle l (mem_support.mp (i ▸ mem_univ x))
   simp [oL,g]
private lemma _O {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_u p)=fullCycleType p+{1}:=by
 have hle:=_b0 p;simp only [fullCycleType,_cj]
 have a:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [a,replicate_add,Multiset.replicate_one,add_assoc]
private lemma _Q {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_aF p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have f:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,f,Perm.sum_cycleType]
   have b:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_x,Perm.mem_support]
   rw [b,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have f:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have g:1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,g,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aO];rfl
   rw [f];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have i:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have a:p u≠ u:=fun hfix => by rw [(_x p u).mpr hfix] at ho;omega
       have j:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr a)
       refine ⟨p.cycleOf u,⟨j,?_⟩,?_⟩
       · rw [← _aK a];exact ho
       · rw [Perm.mem_support,Perm.cycleOf_apply_self];exact a
     · rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have l:c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have a:p u≠ u:=by rw [← l];exact Perm.mem_support.mp hu_in
       have e:p.cycleOf u=c:=by
         have h1:p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr a)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0 | h0
         · rw [Perm.cycleOf_apply_self] at h0;exact a h0
         · exact Perm.mem_support.mp hu_in h0
       rw [_aK a,e,hc_card]
   rw [i,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 n c2 o hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp n).1 (mem_filter.mp o).1 hne;exact hd.disjoint_support
private lemma _aJ {d m : ℕ} {p:Perm (Fin d)}
   (hm:m ∈ fullCycleType p) : ∃ u:Fin d,oL p u=m:=by
 classical
 have e:0 < (fullCycleType p).count m:=Multiset.count_pos.mpr hm
 have a:0 < m:=by
   by_contra h0
   have f:m=0:=by omega
   subst f;simp only [fullCycleType,Multiset.mem_add,Multiset.mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have b:0 < (Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
   rw [← _Q];exact Nat.mul_pos a e
 rcases Finset.card_pos.mp b with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩
private lemma _at {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=b∧fullCycleType y=c∧fullCycleType z=a ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,m,n,o,l,p⟩
 have e:y * z * x=1:=by
   calc y * z * x=x⁻¹ * (x * y * z) * x:=by group
     _=1:=by rw [l];group
 have f:Transitive y z x:=by
   have k:({x,y,z}:Set (Perm (Fin d)))={y,z,x}:=by
     ext g;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto
   intro i j;rcases p i j with ⟨g,hg,q⟩;exact ⟨g,k ▸ hg,q⟩
 exact ⟨y,z,x,n,o,m,e,f⟩
private lemma _k {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_e p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm:m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p:Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,Multiset.mem_add,Multiset.mem_replicate] at hmem;rcases hmem with o | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType o;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have e:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left e;rw [count_add,mul_add,_Q,_Q,_Q]
   have f:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_e p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_o]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_G]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have g:Disjoint
       ((Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [Finset.disjoint_left];intro x l n;rcases mem_image.mp l with ⟨i,_,rfl⟩;rcases mem_image.mp n with ⟨j,_,q⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective q)
   rw [f,Finset.card_union_of_disjoint g,
     card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]
private lemma _br {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (d : x₁ * y₁ * z₁ = 1) (e : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_e x₁ x₂ * swap j₁ j₂) * (_e y₁ y₂ * swap i₁ i₂) * _e z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have k:swap j₁ j₂ * _e y₁ y₂ = _e y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_v]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_F y₁ y₂ u₂).symm
     · have f:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have g:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have i:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have j:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne f g,swap_apply_of_ne_of_ne i j,_v]
   | inr b =>
     simp only [Perm.mul_apply,_F]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_v y₁ y₂ u₁).symm
     · have f:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have g:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have i:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have j:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne f g,swap_apply_of_ne_of_ne i j,_F]
 calc (_e x₁ x₂ * swap j₁ j₂) * (_e y₁ y₂ * swap i₁ i₂) * _e z₁ z₂
     = _e x₁ x₂ * (swap j₁ j₂ * _e y₁ y₂) * swap i₁ i₂ * _e z₁ z₂ := by group
   _=_e x₁ x₂ * (_e y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _e z₁ z₂ := by rw [k]
   _=_e x₁ x₂ * _e y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _e z₁ z₂ := by group
   _=_e x₁ x₂ * _e y₁ y₂ * _e z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_e (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_as,_as]
   _=1:=by rw [d,e,_b3]
private lemma _bs {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (i : x₁ * y₁ * z₁ = 1) (j : x₂ * y₂ * z₂ = 1)
   (s : Transitive x₁ y₁ z₁) (t : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_e x₁ x₂ * swap j₁ j₂) (_e y₁ y₂ * swap i₁ i₂) (_e z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have y:=_br i j u₁ u₂;rw [_B y];set y':=_e y₁ y₂ * swap i₁ i₂;set z':=_e z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have l:y' ∈ G:=subset_closure (by simp)
 have m:z' ∈ G:=subset_closure (by simp)
 have r : ¬ (_e y₁ y₂).SameCycle i₁ i₂ := _g y₁ y₂ u₁ u₂
 have n : ∀ a b:Fin (d₁ + d₂),(_e y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b a5
   have a9:y'.SameCycle a b:=by
     by_cases a3:(_e y₁ y₂).SameCycle i₁ a
     · have aa:(_e y₁ y₂).SameCycle i₁ b:=a3.trans a5;have h1:=(_d (_e y₁ y₂) r a).mpr (Or.inl a3);have h2:=(_d (_e y₁ y₂) r b).mpr (Or.inl aa);exact h1.symm.trans h2
     · by_cases a4:(_e y₁ y₂).SameCycle i₂ a
       · have ab:(_e y₁ y₂).SameCycle i₂ b:=a4.trans a5;have h1:=(_d (_e y₁ y₂) r a).mpr (Or.inr a4);have h2:=(_d (_e y₁ y₂) r b).mpr (Or.inr ab);exact h1.symm.trans h2
       · exact (_j (_e y₁ y₂) a3 a4).mpr a5
   rcases a9 with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G l k,hk⟩
 have d : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_B i).mp s a b;rcases h1 with ⟨g₁,a0,rfl⟩
   induction a0 using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with a6 | a7
     · rw [a6];exact n _ _ ((_h y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [a7];exact ⟨z',m,_v z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,u,f⟩;rcases ih1 (x₂ a) with ⟨g1,v,h⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G v u,by rw [Perm.mul_apply,f,h];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,a1⟩;rw [_p] at a1;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr a1.symm⟩
 have e : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_B j).mp t a b;rcases h2 with ⟨g₂,a2,rfl⟩
   induction a2 using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with a6 | a7
     · rw [a6];exact n _ _ ((_W y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [a7];exact ⟨z',m,_F z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,u,f⟩;rcases ih1 (x₂ a) with ⟨g1,v,h⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G v u,by rw [Perm.mul_apply,f,h];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,a1⟩;rw [_p] at a1;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr a1.symm⟩
 have o : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',l,?_⟩;change _e y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_F]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact d a b
   | inr b =>
     rcases d a u₁ with ⟨g1,v,h⟩;rcases o with ⟨gb,a8,w⟩;rcases e (y₂ u₂) b with ⟨g2,u,f⟩
     exact ⟨g2 * gb * g1,Subgroup.mul_mem G (Subgroup.mul_mem G u a8) v,by
       rw [Perm.mul_apply,Perm.mul_apply,h,show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,
         w,f]⟩
 | inr a =>
   cases sq with
   | inr b => exact e a b
   | inl b =>
     rcases e a (y₂ u₂) with ⟨g1,v,h⟩;rcases o with ⟨gb,a8,w⟩;rcases d u₁ b with ⟨g2,u,f⟩
     have z:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr w.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G u (Subgroup.inv_mem G a8)) v,by
       rw [Perm.mul_apply,Perm.mul_apply,h,z,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,f]⟩
private lemma _ct {m : ℕ} {x y z:Perm (Fin m)} (w:x * y * z=1)
   (ab:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_u x * ty;let y':=_u y;let z':=t * _u z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have d:ty * _u y=_u y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_a4,_K]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_a4,_K]
     · have a3:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have a4:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_K,swap_apply_of_ne_of_ne a3 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne a4 (Fin.succ_ne_zero (y i))]
 have a0:x' * y' * z'=1:=by
   calc x' * y' * z'=_u x * (ty * _u y) * (t * _u z):=by simp [x',y',z',mul_assoc]
     _=_u x * (_u y * t) * (t * _u z):=by rw [d]
     _=_u x * _u y * (t * t) * _u z:=by group
     _=_u x * _u y * _u z:=by simp [t]
     _=_u (x * y * z):=by rw [← _bd,← _bd]
     _=1:=by rw [w,_c3]
 have a5:Transitive x' y' z':=by
   rw [_B a0];have o:=(_B w).mp ab;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have ac:y' ∈ G:=subset_closure (by simp)
   have a2:z' ∈ G:=subset_closure (by simp)
   have ad:z' 0=u.succ:=by simp [z',t,_a4]
   have n : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',ac,rfl⟩,?_⟩
     by_cases a9:z a=u
     · exact ⟨z' * z',G.mul_mem a2 a2,by simp [z',t,_K,_a4,a9]⟩
     · have a6:(z a).succ≠ u.succ:=fun h => a9 (Fin.succ_injective _ h)
       exact ⟨z',a2,by simp [z',t,_K,swap_apply_of_ne_of_ne a6 (Fin.succ_ne_zero (z a))]⟩
   have a1 : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 a7
     induction a7 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (n a).1
       · exact (n a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,ak,h2⟩;rcases ih1 (f2 a) with ⟨g1,al,h1⟩
       exact ⟨g1 * g2,G.mul_mem al ak,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_P g]
   have b : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases o u i with ⟨g0,a7,a8⟩;rcases a1 g0 a7 u with ⟨g,hg,am⟩
     exact ⟨g * z',G.mul_mem hg a2,by simp [ad,am,a8]⟩
   intro i j
   have ae : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ b i
   have af : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ b j
   rcases ae with ⟨gi,a8,hi⟩;rcases af with ⟨gj,an,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem an (G.inv_mem a8),by simp [← hi,hj]⟩
 have ag : ¬ (_u x).SameCycle (y u).succ 0:=_m x (y u);have r : ¬ (_u z).SameCycle u.succ 0:=_m z u
 have ah:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_n (_u x) ag;rw [_O,_C,_T] at h;have k:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [k] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have ai:fullCycleType y'=fullCycleType y+{1}:=_O y
 have aj:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_M (_u z) r;rw [_O,_C,_T] at h;have k:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [k] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have l:z'.SameCycle u.succ 0 :=
   (_t (_u z) r 0).mpr (Or.inr (SameCycle.refl _ 0))
 have p:oL y' 0=1:=_T y
 have q:oL z' 0=oL z u+1:=by
   rw [← _b l,_af (_u z) r,_C,_T]
 refine ⟨a0,a5,ah,ai,aj,p,q,l,?_,?_,?_⟩
 · intro e a6
   have h1 : ¬ (_u z).SameCycle u.succ e.succ:=fun h =>
     a6 ((_s z u e).mp h)
   have h2 : ¬ (_u z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _m z e h.symm
   refine ⟨by rw [_a3 (_u z) h1 h2,_C],fun hsc => ?_⟩
   rcases (_t (_u z) r e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e aa;have h1:(_u z).SameCycle u.succ e.succ:=(_s z u e).mpr aa
   have hsc:z'.SameCycle u.succ e.succ :=
     (_t (_u z) r e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_af (_u z) r,_C,_T,
     _b aa]
 · intro e;exact ⟨_C y e,fun f => _s y e f⟩
private lemma _cr {m : ℕ} {x y z:Perm (Fin m)} (o:x * y * z=1)
   (a8:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _u x * t;let y':=t * _u y;let z':=_u z * t
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have p:x' * y' * z'=1:=by
   calc x' * y' * z'=t * _u x * (t * t) * _u y * _u z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_u x * _u y * _u z) * t:=by simp [t,mul_assoc]
     _=t * _u (x * y * z) * t:=by rw [← _bd,← _bd]
     _=1:=by rw [o,_c3,mul_one];simp [t]
 have a2:Transitive x' y' z':=by
   rw [_B p];have l:=(_B o).mp a8;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have w:y' ∈ G:=subset_closure (by simp)
   have a3:z' ∈ G:=subset_closure (by simp)
   have a9:y' 0=u.succ:=by simp [y',t,_a4]
   have k : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases a6:y a=u
       · exact ⟨y' * y',G.mul_mem w w,by simp [y',t,_K,_a4,a6]⟩
       · have n:(y a).succ≠ u.succ:=fun h => a6 (Fin.succ_injective _ h)
         exact ⟨y',w,by simp [y',t,_K,swap_apply_of_ne_of_ne n (Fin.succ_ne_zero (y a))]⟩
     · by_cases a7:a=u
       · subst a7
         exact ⟨z' * z',G.mul_mem a3 a3,by simp [z',t,_a4,_K]⟩
       · have n:a.succ≠ u.succ:=fun h => a7 (Fin.succ_injective _ h)
         exact ⟨z',a3,by simp [z',t,swap_apply_of_ne_of_ne n (Fin.succ_ne_zero a),_K]⟩
   have q : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 a4
     induction a4 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (k a).1
       · exact (k a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,af,h2⟩;rcases ih1 (f2 a) with ⟨g1,ag,h1⟩
       exact ⟨g1 * g2,G.mul_mem ag af,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_P g]
   have b : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases l u i with ⟨g0,a4,a5⟩;rcases q g0 a4 u with ⟨g,hg,ah⟩
     exact ⟨g * y',G.mul_mem hg w,by simp [a9,ah,a5]⟩
   intro i j
   have aa : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ b i
   have ab : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ b j
   rcases aa with ⟨gi,a5,hi⟩;rcases ab with ⟨gj,ai,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem ai (G.inv_mem a5),by simp [← hi,hj]⟩
 have a0 : ¬ (_u y).SameCycle u.succ 0:=_m y u;have a1 : ¬ (_u z).SameCycle u.succ 0:=_m z u
 have ac:fullCycleType x'=fullCycleType x+{1}:=by
   have r:t=t⁻¹ := by simp [t]
   rw [show x'=t * _u x * t⁻¹ by rw [← r],_ak,_O]
 have ad:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_M (_u y) a0;rw [_O,_C,_T] at h;have d:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [d] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have ae:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_n (_u z) a1;rw [_O,_C,_T] at h;have d:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [d] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨p,a2,ac,ad,ae,?_,?_,?_,?_⟩
 · intro e n
   have h1 : ¬ (_u y).SameCycle u.succ e.succ:=fun h =>
     n ((_s y u e).mp h)
   have h2 : ¬ (_u y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _m y e h.symm
   refine ⟨by rw [_a3 (_u y) h1 h2,_C],fun hsc => ?_⟩
   rcases (_t (_u y) a0 e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e v;have h1:(_u y).SameCycle u.succ e.succ:=(_s y u e).mpr v
   have hsc:y'.SameCycle u.succ e.succ :=
     (_t (_u y) a0 e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_af (_u y) a0,_C,_T,
     _b v]
 · intro e n
   have h1 : ¬ (_u z).SameCycle u.succ e.succ:=fun h =>
     n ((_s z u e).mp h)
   have h2 : ¬ (_u z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _m z e h.symm
   refine ⟨by rw [_r (_u z) h1 h2,_C],fun hsc => ?_⟩
   rcases (_d (_u z) a1 e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e v;have h1:(_u z).SameCycle u.succ e.succ:=(_s z u e).mpr v
   have hsc:z'.SameCycle u.succ e.succ :=
     (_d (_u z) a1 e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_L (_u z) a1,_C,_T,
     _b v]
private lemma _cf {α : Type*} (p:Perm α) {a : α} (ha:p a=a) (k : ℤ) :
   (p ^ k) a=a:=by
 have b:p⁻¹ a=a:=by
   have h1:p⁻¹ (p a)=a:=_P p a
   rwa [ha] at h1
 induction k using Int.induction_on with
 | zero => rfl
 | succ n ih =>
   rw [zpow_add_one,Perm.mul_apply,ha,ih]
 | pred n ih =>
   rw [zpow_sub_one,Perm.mul_apply,b,ih]
private lemma _R {α : Type*} {p:Perm α} {a b : α} (ha:p a=a) :
   p.SameCycle a b↔a=b:=by
 constructor
 · rintro ⟨k,rfl⟩
   exact (_cf p ha k).symm
 · rintro rfl
   exact SameCycle.refl p a
private lemma _aG {α : Type*} (p q:Perm α) (a b : α) :
   (q * p * q⁻¹).SameCycle (q a) (q b)↔p.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   refine ⟨k,?_⟩;rw [conj_zpow] at hk;simp only [Perm.mul_apply,_P] at hk;exact q.injective hk
 · rintro ⟨k,rfl⟩
   refine ⟨k,?_⟩;rw [conj_zpow];simp only [Perm.mul_apply,_P]
private lemma _cq {α : Type*} [Fintype α] [DecidableEq α] (p q:Perm α) (a : α) :
   oL (q * p * q⁻¹) (q a)=oL p a:=by
 classical
 unfold oL
 have b:_J (q * p * q⁻¹) (q a)=(_J p a).image q:=by
   ext x
   simp only [_y,mem_image];constructor
   · intro hx;refine ⟨q⁻¹ x,?_,_p q x⟩;rw [← _aG p q a (q⁻¹ x),_p];exact hx
   · rintro ⟨y,hy,rfl⟩
     exact (_aG p q a y).mpr hy
 rw [b,card_image_of_injective _ q.injective]
private lemma _a1 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) (a : α) (m : ℕ) (hm:0 < m)
   (g:(p ^ m) a=a)
   (h : ∀ i j : ℕ,i < m→ j < m→ (p ^ i) a=(p ^ j) a→ i=j) :
   oL p a=m ∧ ∀ w : α,p.SameCycle a w ↔ ∃ i : ℕ,i < m∧(p ^ i) a=w:=by
 classical
 have e : ∀ w : α,p.SameCycle a w ↔ ∃ i : ℕ,i < m∧(p ^ i) a=w:=by
   intro w;constructor
   · rintro ⟨t,rfl⟩
     have b : ∀ q : ℕ,(p ^ (m * q)) a=a:=by
       intro q
       induction q with
       | zero => rfl
       | succ q ih =>
         rw [Nat.mul_succ,pow_add,Perm.mul_apply,g,ih]
     have f : ∀ n : ℕ,∃ i : ℕ,i < m∧(p ^ i) a=(p ^ n) a:=by
       intro n;refine ⟨n % m,Nat.mod_lt n hm,?_⟩
       conv_rhs => rw [← Nat.div_add_mod n m,add_comm,pow_add,Perm.mul_apply,b]
     cases t with
     | ofNat n =>
       rcases f n with ⟨i,hi,o⟩
       exact ⟨i,hi,by simpa [zpow_natCast] using o⟩
     | negSucc n =>
       let k:=n+1;have r:k≤ m * k:=Nat.le_mul_of_pos_left k hm
       have d:(p ^ (Int.negSucc n)) a=(p ^ (m * k - k)) a:=by
         have h1:(p ^ (k : ℤ)) ((p ^ (Int.negSucc n)) a)=a:=by
           rw [← Perm.mul_apply,← zpow_add]
           have hz:(k : ℤ)+Int.negSucc n=0:=by omega
           rw [hz,zpow_zero];rfl
         have h2:(p ^ (k : ℤ)) ((p ^ (m * k - k)) a)=a:=by
           rw [zpow_natCast,← Perm.mul_apply,← pow_add,
             show k+(m * k - k)=m * k by omega,b]
         exact (p ^ (k : ℤ)).injective (h1.trans h2.symm)
       rcases f (m * k - k) with ⟨i,hi,o⟩;exact ⟨i,hi,o.trans d.symm⟩
   · rintro ⟨i,_,rfl⟩
     exact _q rfl
 have l:_J p a=(Finset.range m).image (fun i => (p ^ i) a):=by
   ext w
   simp only [_y,mem_image,mem_range];exact e w
 refine ⟨?_,e⟩
 unfold oL
 rw [l,Finset.card_image_of_injOn,Finset.card_range];intro i hi j hj s;exact h i j (mem_range.mp hi) (mem_range.mp hj) s
private lemma _X {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) (a : α) :
   (p ^ oL p a) a=a ∧
   (∀ i j : ℕ,i < oL p a→ j < oL p a→ (p ^ i) a=(p ^ j) a→ i=j) ∧
   (∀ w : α,p.SameCycle a w ↔ ∃ i : ℕ,i < oL p a∧(p ^ i) a=w):=by
 classical
 have k : ∃ n : ℕ,0 < n∧(p ^ n) a=a:=by
   refine ⟨orderOf p,orderOf_pos p,?_⟩;rw [pow_orderOf_eq_one];rfl
 let m:=Nat.find k;have b:0 < m∧(p ^ m) a=a:=Nat.find_spec k
 have g : ∀ i j : ℕ,i < m→ j < m→ (p ^ i) a=(p ^ j) a→ i=j:=by
   intro i j hi hj l
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · have d:j - i < m:=by omega
     have e:0 < j - i:=by omega
     have f:(p ^ (j - i)) a=a:=by
       apply (p ^ i).injective
       rw [← Perm.mul_apply,← pow_add,show i+(j - i)=j by omega]
       exact l.symm
     exact Nat.find_min k d ⟨e,f⟩
   · have d:i - j < m:=by omega
     have e:0 < i - j:=by omega
     have f:(p ^ (i - j)) a=a:=by
       apply (p ^ j).injective
       rw [← Perm.mul_apply,← pow_add,show j+(i - j)=i by omega]
       exact l
     exact Nat.find_min k d ⟨e,f⟩
 have h:=_a1 p a m b.1 b.2 g;rw [h.1];exact ⟨b.2,g,h.2⟩
private lemma _b4 {d : ℕ} (p:Perm (Fin d)) :
   (fullCycleType p).count 0=0:=by
 refine count_eq_zero.mpr (fun hmem => ?_);simp only [fullCycleType,Multiset.mem_add,Multiset.mem_replicate] at hmem;rcases hmem with a | ⟨_,h1⟩
 · have:=two_le_of_mem_cycleType a;omega
 · omega
private lemma _N {d k c : ℕ} {p:Perm (Fin d)}
   (hk:0 < k) (hd:k * c=d) (f : ∀ i:Fin d,oL p i=k) :
   fullCycleType p=Multiset.replicate c k:=by
 classical
 ext m
 by_cases hm:m=0
 · subst hm;rw [_b4,count_replicate]
   split_ifs with h
   · omega
   · rfl
 · have b:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left b;rw [_Q,count_replicate]
   by_cases e:m=k
   · subst e;simp only [ite_true]
     have a:Finset.univ.filter (fun u:Fin d => oL p u=m)=Finset.univ:=by
       ext u
       simp [f u]
     rw [a,card_univ,Fintype.card_fin,hd]
   · simp only [Ne.symm e,ite_false,mul_zero]
     have a:Finset.univ.filter (fun u:Fin d => oL p u=m) = ∅ := by
       ext u
       simp [f u,Ne.symm e]
     rw [a,Finset.card_empty]
private lemma _a2 {m n : ℕ} (h:m=n) (x y z:Perm (Fin m)) :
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
private lemma _aa {d : ℕ} (p:Perm (Fin d)) (u:Fin d)
   (k : ℕ) (hk1:1≤ k) (a9:k < oL p u) :
   let v:=(p ^ k) u;let p':=swap u v * p
   ¬ p'.SameCycle u v ∧
   oL p' u=k∧oL p' v=oL p u - k ∧
   fullCycleType p'+{oL p u}=fullCycleType p+{k,oL p u - k} ∧
   (∀ i : ℕ,i < k→ (p' ^ i) u=(p ^ i) u∧p'.SameCycle u ((p ^ i) u)) ∧
   (∀ i : ℕ,i < oL p u - k→ (p' ^ i) v=(p ^ (k+i)) u∧p'.SameCycle v ((p ^ (k+i)) u)) ∧
   (∀ w:Fin d,¬ p.SameCycle u w →
     oL p' w=oL p w ∧ ¬ p'.SameCycle u w ∧ ¬ p'.SameCycle v w ∧
     (∀ w':Fin d,p'.SameCycle w w'↔p.SameCycle w w')∧p' w=p w):=by
 intro v p';obtain ⟨hper,hinj,hchar⟩:=_X p u
 have f : ∀ i : ℕ,i < oL p u →
     p' ((p ^ i) u) =
       if i+1=k then u
       else if i+1=oL p u then v
       else (p ^ (i+1)) u:=by
   intro i hi
   have a2:p ((p ^ i) u)=(p ^ (i+1)) u:=by
     rw [pow_succ',Perm.mul_apply]
   change swap u v (p ((p ^ i) u))=_;rw [a2]
   by_cases h1:i+1=k
   · simp only [h1,ite_true];exact swap_apply_right u v
   · simp only [h1,ite_false]
     by_cases h2:i+1=oL p u
     · simp only [h2,ite_true,hper];exact swap_apply_left u v
     · simp only [h2,ite_false]
       have aa:i+1 < oL p u:=by omega
       have a3:(p ^ (i+1)) u≠ u:=fun heq => by
         have:=hinj (i+1) 0 aa (by omega) (by simpa using heq)
         omega
       have a4:(p ^ (i+1)) u≠ v:=fun heq => by
         have:=hinj (i+1) k aa a9 heq;omega
       exact swap_apply_of_ne_of_ne a3 a4
 have e : ∀ i : ℕ,i < k→ (p' ^ i) u=(p ^ i) u:=by
   intro i
   induction i with
   | zero => intro _;rfl
   | succ i ih =>
     intro hi
     rw [pow_succ',Perm.mul_apply,ih (by omega),f i (by omega)]
     have l:i+1≠ k:=by omega
     have m:i+1≠ oL p u:=by omega
     simp [l,m]
 have q:(p' ^ k) u=u:=by
   have t:k=(k - 1)+1:=by omega
   rw [t,pow_succ',Perm.mul_apply,e (k - 1) (by omega),f (k - 1) (by omega)]
   have h1:(k - 1)+1=k:=by omega
   simp [h1]
 have a:oL p' u=k ∧ ∀ w:Fin d,p'.SameCycle u w ↔ ∃ i : ℕ,i < k∧(p' ^ i) u=w:=by
   refine _a1 p' u k (by omega) q ?_
   intro i j hi hj a0;rw [e i hi,e j hj] at a0
   exact hinj i j (by omega) (by omega) a0
 have g : ∀ i : ℕ,i < oL p u - k→ (p' ^ i) v=(p ^ (k+i)) u:=by
   intro i
   induction i with
   | zero => intro _;simp [v]
   | succ i ih =>
     intro hi
     rw [pow_succ',Perm.mul_apply,ih (by omega),f (k+i) (by omega)]
     have l:k+i+1≠ k:=by omega
     have m:k+i+1≠ oL p u:=by omega
     simp only [l,m,ite_false]
     rw [show k+(i+1)=k+i+1 by omega]
 have r:(p' ^ (oL p u - k)) v=v:=by
   have a5:oL p u - k=(oL p u - k - 1)+1:=by omega
   rw [a5,pow_succ',Perm.mul_apply,g (oL p u - k - 1) (by omega),
     f (k+(oL p u - k - 1)) (by omega)]
   have h1:oL p u≠ k:=by omega
   have h2:k+(oL p u - k - 1)+1=oL p u:=by omega
   rw [h2];simp [h1]
 have b:oL p' v=oL p u - k ∧
     ∀ w:Fin d,p'.SameCycle v w ↔ ∃ i : ℕ,i < oL p u - k∧(p' ^ i) v=w:=by
   refine _a1 p' v (oL p u - k) (by omega) r ?_
   intro i j hi hj a0;rw [g i hi,g j hj] at a0
   have:=hinj (k+i) (k+j) (by omega) (by omega) a0
   omega
 have z : ¬ p'.SameCycle u v:=by
   intro a1;rcases (a.2 v).mp a1 with ⟨i,hi,heq⟩;rw [e i hi] at heq
   have:=hinj i k (by omega) a9 heq
   omega
 have n:swap u v * p'=p:=by
   simp only [p',← mul_assoc,swap_mul_self,one_mul]
 have a6:fullCycleType p'+{oL p u}=fullCycleType p+{k,oL p u - k}:=by
   have h:=_M p' z
   rw [n,a.1,b.1,show k+(oL p u - k)=oL p u by omega] at h
   exact h.symm
 refine ⟨z,a.1,b.1,a6,?_,?_,?_⟩
 · intro i hi;exact ⟨e i hi,(a.2 _).mpr ⟨i,hi,e i hi⟩⟩
 · intro i hi;exact ⟨g i hi,(b.2 _).mpr ⟨i,hi,g i hi⟩⟩
 · intro w hw
   have a7 : ¬ p'.SameCycle u w:=by
     intro a1;rcases (a.2 w).mp a1 with ⟨i,hi,rfl⟩;rw [e i hi] at hw;exact hw (_q rfl)
   have a8 : ¬ p'.SameCycle v w:=by
     intro a1;rcases (b.2 w).mp a1 with ⟨i,hi,rfl⟩;rw [g i hi] at hw;exact hw (_q rfl)
   have s:oL p' w=oL p w:=by
     have h:=_a3 p' a7 a8;rw [n] at h;exact h.symm
   have o : ∀ w':Fin d,p'.SameCycle w w'↔p.SameCycle w w':=by
     intro w';have h:=_V p' (x:=w) (y:=w') a7 a8;rw [n] at h;exact h.symm
   have ab:p' w=p w:=by
     have l:p w≠ u:=by
       intro heq;apply hw;refine ⟨-1,?_⟩;rw [zpow_neg_one];exact (Perm.inv_eq_iff_eq).mpr heq.symm
     have m:p w≠ v:=by
       intro heq;apply hw;have ac:p.SameCycle u v:=_q rfl
       have ad:p.SameCycle v w:=by
         refine ⟨-1,?_⟩;rw [zpow_neg_one];exact (Perm.inv_eq_iff_eq).mpr heq.symm
       exact ac.trans ad
     exact swap_apply_of_ne_of_ne l m
   exact ⟨s,a7,a8,o,ab⟩
private lemma _b6 {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (i : x₁ * y₁ * z₁ = 1) (j : x₂ * y₂ * z₂ = 1)
   (u : Transitive x₁ y₁ z₁) (v : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let x':=_e x₁ x₂;let y':=_e y₁ y₂ * swap i₁ i₂;let z':=swap i₁ i₂ * _e z₁ z₂
   x' * y' * z'=1∧Transitive x' y' z':=by
 intro i₁ i₂ x' y' z'
 have t:x' * y' * z'=1:=by
   calc x' * y' * z'
       = _e x₁ x₂ * _e y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _e z₁ z₂ := by
           simp only [x',y',z'];group
     _=_e x₁ x₂ * _e y₁ y₂ * _e z₁ z₂ := by rw [swap_mul_self,mul_one]
     _=_e (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_as,_as]
     _=1:=by rw [i,j,_b3]
 refine ⟨t,?_⟩;rw [_Z t];set G:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))))
 have l:x' ∈ G:=subset_closure (by simp)
 have m:y' ∈ G:=subset_closure (by simp)
 have r : ¬ (_e y₁ y₂).SameCycle i₁ i₂ := _g y₁ y₂ u₁ u₂
 have n : ∀ a b:Fin (d₁ + d₂),(_e y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b a3
   have ab:y'.SameCycle a b:=by
     by_cases a1:(_e y₁ y₂).SameCycle i₁ a
     · have ac:(_e y₁ y₂).SameCycle i₁ b:=a1.trans a3;have h1:=(_d (_e y₁ y₂) r a).mpr (Or.inl a1);have h2:=(_d (_e y₁ y₂) r b).mpr (Or.inl ac);exact h1.symm.trans h2
     · by_cases a2:(_e y₁ y₂).SameCycle i₂ a
       · have ad:(_e y₁ y₂).SameCycle i₂ b:=a2.trans a3;have h1:=(_d (_e y₁ y₂) r a).mpr (Or.inr a2);have h2:=(_d (_e y₁ y₂) r b).mpr (Or.inr ad);exact h1.symm.trans h2
       · exact (_j (_e y₁ y₂) a1 a2).mpr a3
   rcases ab with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G m k,hk⟩
 have d : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_Z i).mp u a b;rcases h1 with ⟨g₁,y,rfl⟩
   induction y using closure_induction generalizing a with
   | mem s hs =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with a4 | a5
     · rw [a4];exact ⟨x',l,_v x₁ x₂ a⟩
     · rw [a5];exact n _ _ ((_h y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul g1 g2 _ _ ih1 ih2 =>
     rcases ih2 a with ⟨k2,a6,f⟩;rcases ih1 (g2 a) with ⟨k1,a7,h⟩
     exact ⟨k1 * k2,Subgroup.mul_mem G a7 a6,by rw [Perm.mul_apply,f,h];rfl⟩
   | inv g _ ih =>
     rcases ih (g⁻¹ a) with ⟨k,hk,z⟩;rw [_p] at z;exact ⟨k⁻¹,Subgroup.inv_mem G hk,(Perm.inv_eq_iff_eq).mpr z.symm⟩
 have e : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_Z j).mp v a b;rcases h2 with ⟨g₂,a0,rfl⟩
   induction a0 using closure_induction generalizing a with
   | mem s hs =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with a4 | a5
     · rw [a4];exact ⟨x',l,_F x₁ x₂ a⟩
     · rw [a5];exact n _ _ ((_W y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul g1 g2 _ _ ih1 ih2 =>
     rcases ih2 a with ⟨k2,a6,f⟩;rcases ih1 (g2 a) with ⟨k1,a7,h⟩
     exact ⟨k1 * k2,Subgroup.mul_mem G a7 a6,by rw [Perm.mul_apply,f,h];rfl⟩
   | inv g _ ih =>
     rcases ih (g⁻¹ a) with ⟨k,hk,z⟩;rw [_p] at z;exact ⟨k⁻¹,Subgroup.inv_mem G hk,(Perm.inv_eq_iff_eq).mpr z.symm⟩
 have o : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',m,?_⟩;change _e y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_F]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact d a b
   | inr b =>
     rcases d a u₁ with ⟨g1,a8,h⟩;rcases o with ⟨gb,a9,w⟩;rcases e (y₂ u₂) b with ⟨g2,aa,f⟩
     exact ⟨g2 * gb * g1,Subgroup.mul_mem G (Subgroup.mul_mem G aa a9) a8,by
       rw [Perm.mul_apply,Perm.mul_apply,h,
         show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,w,f]⟩
 | inr a =>
   cases sq with
   | inr b => exact e a b
   | inl b =>
     rcases e a (y₂ u₂) with ⟨g1,a8,h⟩;rcases o with ⟨gb,a9,w⟩;rcases d u₁ b with ⟨g2,aa,f⟩
     have x:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr w.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G aa (Subgroup.inv_mem G a9)) a8,
       by rw [Perm.mul_apply,Perm.mul_apply,h,x,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,f]⟩
private lemma _aV (i:Fin 2):oL (swap (0:Fin 2) 1) i=2:=by
 have e:(0:Fin 2)≠ 1:=by decide
 have d:((swap (0:Fin 2) 1) ^ 2) i=i:=by
   rw [pow_two,swap_mul_self];rfl
 have f:swap (0:Fin 2) 1 i≠ i:=by
   fin_cases i
   · simp [e.symm]
   · simp [e]
 have h:=_a1 (swap (0:Fin 2) 1) i 2 (by omega) d (by
   intro a b ha hb g
   rcases a with _ | _ | a <;> rcases b with _ | _ | b
   · rfl
   · exact absurd g.symm f
   · omega
   · exact absurd g f
   · rfl
   · omega
   · omega
   · omega
   · omega)
 exact h.1
private lemma _Y:fullCycleType (swap (0:Fin 2) 1)={2}:=by
 simpa using _N (d:=2) (k:=2) (c:=1)
   (p:=swap (0:Fin 2) 1) (by omega) (by omega) _aV
private lemma _a8:fullCycleType (1:Perm (Fin 2))={1,1}:=by
 have a : ∀ i:Fin 2,oL (1:Perm (Fin 2)) i=1:=fun i =>
   (_x (1:Perm (Fin 2)) i).mpr rfl
 have h:=_N (d:=2) (k:=1) (c:=2)
   (p:=(1:Perm (Fin 2))) (by omega) (by omega) a
 simpa [replicate_succ] using h
private lemma _c5 {d : ℕ} {x y z:Perm (Fin d)}
   (a3:x * y * z=1) (a9:Transitive x y z) (p:Fin d) :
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
 let g : Perm (Fin 2):=swap 0 1;let b : Perm (Fin 2):=1;let a : Perm (Fin 2):=swap 0 1
 have m : g * b * a = 1:=by simp [g,b,a]
 have u : Transitive g b a := by
   rw [_B m];intro i j
   fin_cases i <;> fin_cases j
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨a,subset_closure (by simp),by decide⟩
   · exact ⟨a,subset_closure (by simp),by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 let ι : Fin d ↪ Fin (d+2) :=
   ⟨fun i => finSumFinEquiv (Sum.inl i),fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
 let e : Fin (d+2) := ι p;let f : Fin (d+2):=finSumFinEquiv (Sum.inr (0:Fin 2));let x':=_e x g;let y':=_e y b * swap e f;let z':=swap e f * _e z a;have r:=_b6 a3 m a9 u p 0;have a1 : ¬ (_e y b).SameCycle e f := _g y b p 0;have a2 : ¬ (_e z a).SameCycle e f := _g z a p 0;have k : ∀ v:Fin d,oL (_e y b) (ι v)=oL y v:=fun v => _o y b v;have l : ∀ v:Fin d,oL (_e z a) (ι v)=oL z v:=fun v => _o z a v
 have n:oL (_e y b) f = 1:=by
   rw [show f = finSumFinEquiv (Sum.inr (0:Fin 2)) from rfl,_G,
     (_x b 0).mpr rfl]
 have o:oL (_e z a) f = 2:=by
   rw [show f = finSumFinEquiv (Sum.inr (0:Fin 2)) from rfl,_G,_aV]
 have aa:fullCycleType x'=fullCycleType x+{2}:=by
   rw [_k,_Y]
 have ab:fullCycleType y'+{oL y p}=fullCycleType y+{oL y p+1}+{1}:=by
   have h:=_n (_e y b) a1
   rw [_k,_a8,
     show e = ι p from rfl,k p,n] at h
   have a4:({oL y p,1}:Multiset ℕ)={oL y p}+{1}:=rfl;have ac:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [a4,ac] at h
   have h1:(fullCycleType y'+{oL y p})+{1}=(fullCycleType y+{oL y p+1}+{1})+{1}:=by
     calc (fullCycleType y'+{oL y p})+{1}
         = fullCycleType y'+({oL y p}+{1}):=by ac_rfl
       _=fullCycleType y+({1}+{1})+{oL y p+1}:=h
       _=(fullCycleType y+{oL y p+1}+{1})+{1}:=by ac_rfl
   exact add_right_cancel h1
 have ad:fullCycleType z'+{oL z p}=fullCycleType z+{oL z p+2}:=by
   have h:=_M (_e z a) a2
   rw [_k,_Y,
     show e = ι p from rfl,l p,o] at h
   have a4:({oL z p,2}:Multiset ℕ)={oL z p}+{2}:=rfl;rw [a4] at h
   have h1:(fullCycleType z'+{oL z p})+{2}=(fullCycleType z+{oL z p+2})+{2}:=by
     calc (fullCycleType z'+{oL z p})+{2}
         = fullCycleType z'+({oL z p}+{2}):=by ac_rfl
       _=fullCycleType z+{2}+{oL z p+2}:=h
       _=(fullCycleType z+{oL z p+2})+{2}:=by ac_rfl
   exact add_right_cancel h1
 have s:oL y' e = oL y p+1:=by
   rw [_L (_e y b) a1,show e = ι p from rfl,k p,n]
 have t:oL z' e = oL z p+2:=by
   rw [_af (_e z a) a2,show e = ι p from rfl,l p,o]
 refine ⟨x',y',z',ι,r.1,r.2,aa,ab,ad,s,t,?_,?_,?_,?_,?_⟩
 · intro v;exact ⟨_v x g v,_o x g v,fun w => _h x g v w⟩
 · intro v hv;have h1:(_e y b).SameCycle e (ι v):=(_h y b p v).mpr hv;have q:y'.SameCycle e (ι v):=(_d (_e y b) a1 (ι v)).mpr (Or.inl h1)
   exact ⟨q,by rw [← _b q,s]⟩
 · intro v hv;have h1 : ¬ (_e y b).SameCycle e (ι v):=fun h => hv ((_h y b p v).mp h);have h2 : ¬ (_e y b).SameCycle f (ι v):=fun h => _g y b v 0 h.symm
   refine ⟨?_,by rw [_r (_e y b) h1 h2,k v]⟩
   intro q;rcases (_d (_e y b) a1 (ι v)).mp q with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro v hv;have h1:(_e z a).SameCycle e (ι v):=(_h z a p v).mpr hv;have q:z'.SameCycle e (ι v):=(_t (_e z a) a2 (ι v)).mpr (Or.inl h1)
   exact ⟨q,by rw [← _b q,t]⟩
 · intro v hv;have h1 : ¬ (_e z a).SameCycle e (ι v):=fun h => hv ((_h z a p v).mp h);have h2 : ¬ (_e z a).SameCycle f (ι v):=fun h => _g z a v 0 h.symm
   have a5 : ¬ z'.SameCycle e (ι v):=by
     intro q;rcases (_t (_e z a) a2 (ι v)).mp q with ha | hb
     · exact h1 ha
     · exact h2 hb
   have a6 : ι (z v)≠ e := by
     intro a8;have ae:z v=p := ι.injective a8;apply hv;refine ⟨-1,?_⟩;rw [zpow_neg_one];exact (Perm.inv_eq_iff_eq).mpr ae.symm
   have a7 : ι (z v)≠ f := fun a8 => Sum.inl_ne_inr (finSumFinEquiv.injective a8)
   have a0:z' (ι v) = ι (z v):=by
     change swap e f (_e z a (finSumFinEquiv (Sum.inl v))) = ι (z v)
     rw [_v,show finSumFinEquiv (Sum.inl (z v)) = ι (z v) from rfl,
       swap_apply_of_ne_of_ne a6 a7]
   refine ⟨a5,by rw [_a3 (_e z a) h1 h2,l v],
     fun w => by
       rw [_V (_e z a) h1 h2]
       exact _h z a v w,a0⟩
private lemma _aY {d : ℕ} {x y z:Perm (Fin d)}
   (a3:x * y * z=1) (ad:Transitive x y z) (p:Fin d) (m : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+2 * m))) (ι : Fin d ↪ Fin (d+2 * m)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate m 2 ∧
     fullCycleType y'+{oL y p}=fullCycleType y+{oL y p+m}+Multiset.replicate m 1 ∧
     fullCycleType z'+{oL z p}=fullCycleType z+{oL z p+2 * m} ∧
     oL y' (ι p)=oL y p+m∧oL z' (ι p)=oL z p+2 * m ∧
     (∀ v:Fin d,x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,y.SameCycle p v→ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y p+m) ∧
     (∀ v:Fin d,¬ y.SameCycle p v→ ¬ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y v) ∧
     (∀ v:Fin d,z.SameCycle p v→ z'.SameCycle (ι p) (ι v)∧oL z' (ι v)=oL z p+2 * m) ∧
     (∀ v:Fin d,¬ z.SameCycle p v→ ¬ z'.SameCycle (ι p) (ι v)∧oL z' (ι v)=oL z v ∧
       (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)∧z' (ι v) = ι (z v)):=by
 induction m with
 | zero =>
   refine ⟨x,y,z,Function.Embedding.refl _,a3,ad,by simp,by simp,by simp,
     by simp,by simp,fun v => ⟨rfl,rfl,fun _ => Iff.rfl⟩,
     fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun v hv => ⟨hv,rfl⟩,
     fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun v hv => ⟨hv,rfl,fun _ => Iff.rfl,rfl⟩⟩
 | succ m ih =>
   rcases ih with ⟨x1,y1,z1,ι1,n,a7,a8,a9,aa,f,g,
     hx1,hy1_s,hy1_n,hz1_s,hz1_n⟩
   rcases _c5 n a7 (ι1 p) with
     ⟨x2,y2,z2,ι2,o,ab,ac,q,r,s,t,
       hx2,hy2_s,hy2_n,hz2_s,hz2_n⟩
   have k:(d+2 * m)+2=d+2 * (m+1):=by omega
   let e:=finCongr k;have l:=_a2 k x2 y2 z2;rcases l with ⟨j,u,a0,a1,a2,h,a,b⟩;let x':=e.permCongr x2;let y':=e.permCongr y2;let z':=e.permCongr z2;let ι : Fin d ↪ Fin (d+2 * (m+1)):=(ι1.trans ι2).trans e.toEmbedding
   have a4:fullCycleType x'=fullCycleType x+Multiset.replicate (m+1) 2:=by
     rw [a0,ac,a8,replicate_succ,← _a]
     ac_rfl
   have a5:fullCycleType y'+{oL y p} =
       fullCycleType y+{oL y p+(m+1)}+Multiset.replicate (m+1) 1:=by
     rw [a1];rw [f] at q
     have i:(fullCycleType y2+{oL y p})+{oL y p+m} =
         (fullCycleType y+{oL y p+(m+1)}+Multiset.replicate (m+1) 1)+{oL y p+m}:=by
       calc (fullCycleType y2+{oL y p})+{oL y p+m}
           = (fullCycleType y2+{oL y p+m})+{oL y p}:=by ac_rfl
         _=(fullCycleType y1+{oL y p+m+1}+{1})+{oL y p}:=by rw [q]
         _=(fullCycleType y1+{oL y p})+{oL y p+m+1}+{1}:=by ac_rfl
         _=(fullCycleType y+{oL y p+m}+Multiset.replicate m 1)+{oL y p+m+1}+{1}:=by
               rw [a9]
         _=(fullCycleType y+{oL y p+(m+1)}+Multiset.replicate (m+1) 1)+{oL y p+m}:=by
               rw [replicate_succ,← _a,
                 show oL y p+(m+1)=oL y p+m+1 by omega]
               ac_rfl
     exact add_right_cancel i
   have a6:fullCycleType z'+{oL z p}=fullCycleType z+{oL z p+2 * (m+1)}:=by
     rw [a2];rw [g] at r
     have i:(fullCycleType z2+{oL z p})+{oL z p+2 * m} =
         (fullCycleType z+{oL z p+2 * (m+1)})+{oL z p+2 * m}:=by
       calc (fullCycleType z2+{oL z p})+{oL z p+2 * m}
           = (fullCycleType z2+{oL z p+2 * m})+{oL z p}:=by ac_rfl
         _=(fullCycleType z1+{oL z p+2 * m+2})+{oL z p}:=by rw [r]
         _=(fullCycleType z1+{oL z p})+{oL z p+2 * m+2}:=by ac_rfl
         _=(fullCycleType z+{oL z p+2 * m})+{oL z p+2 * m+2}:=by rw [aa]
         _=(fullCycleType z+{oL z p+2 * (m+1)})+{oL z p+2 * m}:=by
               rw [show oL z p+2 * (m+1)=oL z p+2 * m+2 by omega];ac_rfl
     exact add_right_cancel i
   refine ⟨x',y',z',ι,j o,u ab,a4,a5,a6,?_,?_,?_,?_,?_,?_,?_⟩
   · change oL y' (e (ι2 (ι1 p)))=_;rw [(a _).2.1,s,f];omega
   · change oL z' (e (ι2 (ι1 p)))=_;rw [(a _).2.2,t,g];omega
   · intro v;refine ⟨?_,?_,fun w => ?_⟩
     · change x' (e (ι2 (ι1 v)))=e (ι2 (ι1 (x v)));rw [(h _).1,(hx2 (ι1 v)).1,(hx1 v).1]
     · change oL x' (e (ι2 (ι1 v)))=oL x v;rw [(a _).1,(hx2 (ι1 v)).2.1,(hx1 v).2.1]
     · change x'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔_;rw [(b _ _).1,(hx2 (ι1 v)).2.2 (ι1 w),(hx1 v).2.2 w]
   · intro v hv;have h1:=hy1_s v hv;have h2:=hy2_s (ι1 v) h1.1;refine ⟨?_,?_⟩
     · change y'.SameCycle (e (ι2 (ι1 p))) (e (ι2 (ι1 v)));exact (b _ _).2.1.mpr h2.1
     · change oL y' (e (ι2 (ι1 v)))=_;rw [(a _).2.1,h2.2,f];omega
   · intro v hv;have h1:=hy1_n v hv;have h2:=hy2_n (ι1 v) h1.1;refine ⟨?_,?_⟩
     · change ¬ y'.SameCycle (e (ι2 (ι1 p))) (e (ι2 (ι1 v)));rw [(b _ _).2.1];exact h2.1
     · change oL y' (e (ι2 (ι1 v)))=_;rw [(a _).2.1,h2.2,h1.2]
   · intro v hv;have h1:=hz1_s v hv;have h2:=hz2_s (ι1 v) h1.1;refine ⟨?_,?_⟩
     · change z'.SameCycle (e (ι2 (ι1 p))) (e (ι2 (ι1 v)));exact (b _ _).2.2.mpr h2.1
     · change oL z' (e (ι2 (ι1 v)))=_;rw [(a _).2.2,h2.2,g];omega
   · intro v hv;have h1:=hz1_n v hv;have h2:=hz2_n (ι1 v) h1.1;refine ⟨?_,?_,fun w => ?_,?_⟩
     · change ¬ z'.SameCycle (e (ι2 (ι1 p))) (e (ι2 (ι1 v)));rw [(b _ _).2.2];exact h2.1
     · change oL z' (e (ι2 (ι1 v)))=_;rw [(a _).2.2,h2.2.1,h1.2.1]
     · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔_;rw [(b _ _).2.2,h2.2.2.1 (ι1 w),h1.2.2.1 w]
     · change z' (e (ι2 (ι1 v)))=e (ι2 (ι1 (z v)));rw [(h _).2.2,h2.2.2.2,h1.2.2.2]
private lemma _ap {d : ℕ} {x y z:Perm (Fin d)}
   (a:x * y * z=1) (e:Transitive x y z) (p:Fin d) (m : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+2 * m))) (ι : Fin d ↪ Fin (d+2 * m)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate m 2 ∧
     fullCycleType y'+{oL y p}=fullCycleType y+{oL y p+m}+Multiset.replicate m 1 ∧
     fullCycleType z'+{oL z p}=fullCycleType z+{oL z p+2 * m} ∧
     oL y' (ι p)=oL y p+m∧oL z' (ι p)=oL z p+2 * m ∧
     (∀ v:Fin d,x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,y.SameCycle p v→ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y p+m) ∧
     (∀ v:Fin d,¬ y.SameCycle p v→ ¬ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y v) ∧
     (∀ v:Fin d,z.SameCycle p v→ z'.SameCycle (ι p) (ι v)∧oL z' (ι v)=oL z p+2 * m) ∧
     (∀ v:Fin d,¬ z.SameCycle p v→ ¬ z'.SameCycle (ι p) (ι v)∧oL z' (ι v)=oL z v ∧
       (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 rcases _aY a e p m with
   ⟨x',y',z',ι,h1,h2,h3,h4,h5,h6,h7,h8,h9,f,g,b⟩
 exact ⟨x',y',z',ι,h1,h2,h3,h4,h5,h6,h7,h8,h9,f,g,
   fun v hv => ⟨(b v hv).1,(b v hv).2.1,(b v hv).2.2.1⟩⟩
private lemma _aD {d : ℕ} {x y z:Perm (Fin d)}
   (bk:x * y * z=1) (c6:Transitive x y z)
   (p:Fin d) (c_new : ℕ) (c7:1≤ c_new) (hc2:c_new≤ oL z p)
   (ax:y.SameCycle p ((z ^ (c_new - 1)) p)) :
   ∃ (x' y' z':Perm (Fin (d+2))) (ι : Fin d ↪ Fin (d+2)) (a b:Fin (d+2)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     a≠ b∧x' a=b∧x' b=a ∧
     fullCycleType x'=fullCycleType x+{2} ∧
     fullCycleType y'+{oL y p}=fullCycleType y+{oL y p+2} ∧
     fullCycleType z'+{oL z p}=fullCycleType z+{c_new,oL z p+2 - c_new} ∧
     ¬ z'.SameCycle a b∧oL z' a=c_new∧oL z' b=oL z p+2 - c_new ∧
     y'.SameCycle (ι p) a∧y'.SameCycle (ι p) b∧oL y' a=oL y p+2∧oL y' b=oL y p+2 ∧
     (∀ i : ℕ,i < c_new - 1→ z'.SameCycle a (ι ((z ^ i) p))) ∧
     (∀ i : ℕ,c_new - 1≤ i→ i < oL z p→ z'.SameCycle b (ι ((z ^ i) p))) ∧
     (∀ v:Fin d,x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,y.SameCycle p v→ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y p+2) ∧
     (∀ v:Fin d,¬ y.SameCycle p v→ ¬ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y v) ∧
     (∀ v:Fin d,¬ z.SameCycle p v→ ¬ z'.SameCycle a (ι v) ∧ ¬ z'.SameCycle b (ι v) ∧
       oL z' (ι v)=oL z v∧(∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)) ∧
     (∀ w:Fin (d+2),w=a∨w=b ∨ ∃ v:Fin d,ι v=w) ∧
     (∀ v:Fin d,ι v≠ a ∧ ι v≠ b) ∧
     (c_new=1→ ∀ v:Fin d,z v≠ p→ z' (ι v) = ι (z v)):=by
 let ι : Fin d ↪ Fin (d+2) :=
   ⟨fun i => finSumFinEquiv (Sum.inl i),fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
 let a:Fin (d+2):=finSumFinEquiv (Sum.inr (0:Fin 2));let b:Fin (d+2):=finSumFinEquiv (Sum.inr (1:Fin 2));let q:=(z ^ (c_new - 1)) p;let x':=_e x (swap (0:Fin 2) 1);let e := _e y (1:Perm (Fin 2));let f := e * swap (ι p) b;let y':=f * swap (ι q) a;let l := _e z (swap (0:Fin 2) 1);let o := swap (ι p) b * l;let z':=swap (ι q) a * o
 have c8:a≠ b:=fun h => by
   have:(0:Fin 2)=1:=Sum.inr.inj (finSumFinEquiv.injective h)
   exact absurd this (by decide)
 have ba:x' * y' * z'=1:=by
   calc x' * y' * z'
       = _e x (swap 0 1) * e * swap (ι p) b * (swap (ι q) a * swap (ι q) a) *
           swap (ι p) b * l := by simp only [x',y',f,z',o];group
     _=_e x (swap 0 1) * e * (swap (ι p) b * swap (ι p) b) * l := by
           rw [swap_mul_self,mul_one];group
     _=_e x (swap 0 1) * e * l := by rw [swap_mul_self,mul_one]
     _=_e (x * y * z) (swap 0 1 * 1 * swap 0 1):=by
           simp only [e,l,_as]
     _=1:=by rw [bk,mul_one,swap_mul_self,_b3]
 have c9:x' a=b:=by
   change _e x (swap 0 1) (finSumFinEquiv (Sum.inr 0))=finSumFinEquiv (Sum.inr 1);rw [_F];rfl
 have ca:x' b=a:=by
   change _e x (swap 0 1) (finSumFinEquiv (Sum.inr 1))=finSumFinEquiv (Sum.inr 0);rw [_F];rfl
 have cb:fullCycleType x'=fullCycleType x+{2}:=by
   rw [_k,_Y]

 have r : ∀ v:Fin d,oL e (ι v)=oL y v:=fun v => _o y 1 v
 have a4 : ∀ v w:Fin d,e.SameCycle (ι v) (ι w)↔y.SameCycle v w :=
   fun v w => _h y 1 v w
 have m : ¬ e.SameCycle (ι p) b:=_g y 1 p 1
 have ai:oL e b=1:=by
   rw [show e = _e y 1 from rfl,show b=finSumFinEquiv (Sum.inr (1:Fin 2)) from rfl,
     _G,(_x (1:Perm (Fin 2)) 1).mpr rfl]
 have ay:oL e a=1:=by
   rw [show e = _e y 1 from rfl,show a=finSumFinEquiv (Sum.inr (0:Fin 2)) from rfl,
     _G,(_x (1:Perm (Fin 2)) 0).mpr rfl]
 have br:fullCycleType f + {oL y p}=fullCycleType y+{oL y p+1}+{1}:=by
   have h:=_n e m;rw [show e = _e y 1 from rfl] at h;rw [_k,_a8] at h
   rw [show oL (_e y 1) (ι p)=oL y p from r p,
     show oL (_e y 1) b=1 from ai] at h
   have bl:({oL y p,1}:Multiset ℕ)={oL y p}+{1}:=rfl;have cc:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [bl,cc] at h
   have h1:(fullCycleType f + {oL y p})+{1}=(fullCycleType y+{oL y p+1}+{1})+{1}:=by
     calc (fullCycleType f + {oL y p})+{1}
         = fullCycleType f + ({oL y p}+{1}):=by ac_rfl
       _=fullCycleType y+({1}+{1})+{oL y p+1}:=h
       _=(fullCycleType y+{oL y p+1}+{1})+{1}:=by ac_rfl
   exact add_right_cancel h1
 have t:f.SameCycle (ι p) (ι q) :=
   (_d e m (ι q)).mpr (Or.inl ((a4 p q).mpr ax))
 have bb:f.SameCycle (ι p) b :=
   (_d e m b).mpr (Or.inr (SameCycle.refl _ b))
 have az:oL f (ι p)=oL y p+1:=by
   rw [_L e m,r p,ai]
 have aj:oL f (ι q)=oL y p+1:=by
   rw [← _b t,az]
 have a7 : ¬ e.SameCycle (ι p) a:=_g y 1 p 0
 have a8 : ¬ e.SameCycle b a:=by
   intro h;have h1:(1:Perm (Fin 2)).SameCycle 1 0:=(_W y 1 1 0).mp h;have h2:(1:Fin 2)=0:=(_R rfl).mp h1
   exact absurd h2 (by decide)
 have b0 : ¬ f.SameCycle (ι p) a:=by
   intro h;rcases (_d e m a).mp h with h1 | h2
   · exact a7 h1
   · exact a8 h2
 have n : ¬ f.SameCycle (ι q) a:=fun h => b0 (t.trans h)
 have ak:oL f a=1:=by
   rw [_r e a7 a8,ay]
 have bs:fullCycleType y'+{oL y p}=fullCycleType y+{oL y p+2}:=by
   have h:=_n f n;rw [aj,ak] at h;have bl:({oL y p+1,1}:Multiset ℕ)={oL y p+1}+{1}:=rfl;rw [bl] at h
   have bc:(fullCycleType y'+{oL y p})+({oL y p+1}+{1}) =
       (fullCycleType y+{oL y p+2})+({oL y p+1}+{1}):=by
     calc (fullCycleType y'+{oL y p})+({oL y p+1}+{1})
         = (fullCycleType y'+({oL y p+1}+{1}))+{oL y p}:=by ac_rfl
       _=(fullCycleType f + {oL y p+1+1})+{oL y p}:=by rw [h]
       _=(fullCycleType f + {oL y p})+{oL y p+2}:=by
             rw [show oL y p+1+1=oL y p+2 by omega];ac_rfl
       _=(fullCycleType y+{oL y p+1}+{1})+{oL y p+2}:=by rw [br]
       _=(fullCycleType y+{oL y p+2})+({oL y p+1}+{1}):=by ac_rfl
   exact add_right_cancel bc
 have a9:y'.SameCycle (ι q) (ι p) :=
   (_d f n (ι p)).mpr (Or.inl t.symm)
 have aq:y'.SameCycle (ι q) a :=
   (_d f n a).mpr (Or.inr (SameCycle.refl _ a))
 have ar:y'.SameCycle (ι q) b :=
   (_d f n b).mpr (Or.inl (t.symm.trans bb))
 have as:y'.SameCycle (ι p) a:=a9.symm.trans aq;have au:y'.SameCycle (ι p) b:=a9.symm.trans ar
 have aa:oL y' (ι q)=oL y p+2:=by
   rw [_L f n,aj,ak]
 have b1:oL y' a=oL y p+2:=by rw [← _b aq,aa]
 have b2:oL y' b=oL y p+2:=by rw [← _b ar,aa]
 have a5 : ∀ v:Fin d,y.SameCycle p v →
     y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y p+2:=by
   intro v hv
   have h1:f.SameCycle (ι p) (ι v) :=
     (_d e m (ι v)).mpr (Or.inl ((_h y 1 p v).mpr hv))
   have h2:y'.SameCycle (ι q) (ι v) :=
     (_d f n (ι v)).mpr (Or.inl (t.symm.trans h1))
   exact ⟨a9.symm.trans h2,by rw [← _b h2,aa]⟩
 have a0 : ∀ v:Fin d,¬ y.SameCycle p v →
     ¬ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y v ∧
     (∀ w:Fin d,y'.SameCycle (ι v) (ι w)↔y.SameCycle v w):=by
   intro v hv;have bd : ¬ e.SameCycle (ι p) (ι v):=fun h => hv ((_h y 1 p v).mp h);have be : ¬ e.SameCycle b (ι v):=fun h => _g y 1 v 1 h.symm;have cd : ¬ e.SameCycle a (ι v):=fun h => _g y 1 v 0 h.symm
   have bt : ¬ f.SameCycle (ι p) (ι v):=by
     intro h;rcases (_d e m (ι v)).mp h with ha | hb
     · exact bd ha
     · exact be hb
   have bu : ¬ f.SameCycle (ι q) (ι v):=fun h => bt (t.trans h)
   have bm : ¬ f.SameCycle a (ι v):=by
     intro h;exact cd ((_j e a7 a8).mp h)
   have bv : ¬ y'.SameCycle (ι p) (ι v):=by
     intro h;have hq:y'.SameCycle (ι q) (ι v):=a9.trans h;rcases (_d f n (ι v)).mp hq with ha | hb
     · exact bu ha
     · exact bm hb
   refine ⟨bv,?_,fun w => ?_⟩
   · rw [_r f bu bm,_r e bd be,r v]
   · rw [_j f bu bm,_j e bd be,
       a4 v w]

 have bw:Transitive x' y' z':=by
   rw [_Z ba];set G:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d+2))))
   have b3:x' ∈ G:=subset_closure (by simp)
   have ab:y' ∈ G:=subset_closure (by simp)
   have b4 : ∀ v:Fin d,∃ g ∈ G,g (ι v) = ι (y v):=by
     intro v
     have ce:y'.SameCycle (ι v) (ι (y v)):=by
       by_cases hv:y.SameCycle p v
       · have cf:y.SameCycle p (y v):=hv.trans ⟨1,by simp⟩
         exact (a5 v hv).1.symm.trans (a5 (y v) cf).1
       · exact (a0 v hv).2.2 (y v) |>.mpr ⟨1,by simp⟩
     rcases ce with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G ab k,hk⟩
   have af : ∀ v w:Fin d,∃ g ∈ G,g (ι v) = ι w:=by
     intro v w;rcases (_Z bk).mp c6 v w with ⟨g0,ci,rfl⟩
     induction ci using closure_induction generalizing v with
     | mem s hs =>
       simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with cj | ck
       · rw [cj];exact ⟨x',b3,_v x (swap 0 1) v⟩
       · rw [ck];exact b4 v
     | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
     | mul g1 g2 _ _ ih1 ih2 =>
       rcases ih2 v with ⟨k2,cl,c2⟩;rcases ih1 (g2 v) with ⟨k1,cm,c3⟩
       exact ⟨k1 * k2,Subgroup.mul_mem G cm cl,by rw [Perm.mul_apply,c2,c3];rfl⟩
     | inv g _ ih =>
       rcases ih (g⁻¹ v) with ⟨k,hk,heq⟩;rw [_p] at heq;exact ⟨k⁻¹,Subgroup.inv_mem G hk,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
   have ad : ∀ w:Fin (d+2),∃ g ∈ G,g (ι p)=w:=by
     intro w;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective w
     cases s with
     | inl v => exact af p v
     | inr j =>
       fin_cases j
       · rcases as with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G ab k,hk⟩
       · rcases au with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G ab k,hk⟩
   intro u w;rcases ad u with ⟨gu,cn,hu⟩;rcases ad w with ⟨gw,co,hw⟩
   exact ⟨gw * gu⁻¹,Subgroup.mul_mem G co (Subgroup.inv_mem G cn),by
     rw [Perm.mul_apply,← hu,_P,hw]⟩

 have ac : ∀ v:Fin d,l (ι v) = ι (z v):=fun v => _v z (swap 0 1) v;have a1 : ∀ v:Fin d,oL l (ι v)=oL z v:=fun v => _o z (swap 0 1) v
 have ag : ∀ v w:Fin d,l.SameCycle (ι v) (ι w)↔z.SameCycle v w :=
   fun v w => _h z (swap 0 1) v w
 have a2 : ¬ l.SameCycle (ι p) b:=_g z (swap 0 1) p 1
 have al:oL l b=2:=by
   rw [show l = _e z (swap 0 1) from rfl,
     show b=finSumFinEquiv (Sum.inr (1:Fin 2)) from rfl,_G,_aV]
 have bx:fullCycleType o + {oL z p}=fullCycleType z+{oL z p+2}:=by
   have h:=_M l a2;rw [show l = _e z (swap 0 1) from rfl] at h;rw [_k,_Y] at h
   rw [show oL (_e z (swap 0 1)) (ι p)=oL z p from a1 p,
     show oL (_e z (swap 0 1)) b=2 from al] at h
   have bl:({oL z p,2}:Multiset ℕ)={oL z p}+{2}:=rfl;rw [bl] at h;simpa [add_assoc,add_comm,add_left_comm] using h
 have bf:l.SameCycle b a:=by
   refine (_W z (swap 0 1) 1 0).mpr ⟨1,?_⟩;simp
 have av:o.SameCycle (ι p) a :=
   (_t l a2 a).mpr (Or.inr bf)
 have am:oL o a=oL z p+2:=by
   rw [← _b av,_af l a2,a1 p,al]
 obtain ⟨hz_per,hz_inj,_⟩:=_X z p
 have bn:o a = ι p:=by
   change swap (ι p) b (l a) = ι p
   have bz:l a=b:=by
     change _e z (swap 0 1) (finSumFinEquiv (Sum.inr 0))=finSumFinEquiv (Sum.inr 1);rw [_F];rfl
   rw [bz,swap_apply_right]
 have a3 : ∀ i : ℕ,i < oL z p→ (o ^ (i+1)) a = ι ((z ^ i) p):=by
   intro i
   induction i with
   | zero => intro _;simpa using bn
   | succ i ih =>
     intro hi
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     change swap (ι p) b (l (ι ((z ^ i) p))) = ι ((z ^ (i+1)) p)
     rw [ac,show z ((z ^ i) p)=(z ^ (i+1)) p by rw [pow_succ',Perm.mul_apply]]
     have b5 : ι ((z ^ (i+1)) p)≠ ι p:=by
       intro heq
       have h:=hz_inj (i+1) 0 hi (by omega) (by simpa using ι.injective heq)
       omega
     have bg : ι ((z ^ (i+1)) p)≠ b:=fun heq =>
       Sum.inl_ne_inr (finSumFinEquiv.injective heq)
     exact swap_apply_of_ne_of_ne b5 bg
 have an:(o ^ (oL z p+1)) a=b:=by
   have hL:0 < oL z p:=_aF z p
   have heq:oL z p+1=(oL z p - 1+1)+1:=by omega
   rw [heq,pow_succ',Perm.mul_apply,a3 (oL z p - 1) (by omega)]
   change swap (ι p) b (l (ι ((z ^ (oL z p - 1)) p)))=b
   have b6:z ((z ^ (oL z p - 1)) p)=(z ^ oL z p) p:=by
     rw [← Perm.mul_apply,← pow_succ',show oL z p - 1+1=oL z p by omega]
   rw [ac,b6,hz_per];exact swap_apply_left (ι p) b
 have ae:(o ^ c_new) a = ι q:=by
   have h:=a3 (c_new - 1) (by omega)
   rwa [show c_new - 1+1=c_new by omega] at h
 have ah:=_aa o a c_new c7 (by rw [am];omega)
 dsimp only at ah
 have bh:swap a ((o ^ c_new) a) * o = z':=by
   rw [ae,swap_comm]
 rw [bh,ae,am] at ah;rcases ah with ⟨bj,b8,b9,aw,ao,a6,ap⟩
 have bq:z'.SameCycle (ι q) b:=by
   have h:=(a6 (oL z p+1 - c_new) (by omega)).2
   rwa [show c_new+(oL z p+1 - c_new)=oL z p+1 by omega,an] at h
 have bi : ¬ z'.SameCycle a b:=fun h => bj (h.trans bq.symm)
 have b7:oL z' b=oL z p+2 - c_new:=by
   rw [← _b bq,b9]
 have c0:fullCycleType z'+{oL z p}=fullCycleType z+{c_new,oL z p+2 - c_new}:=by
   have bc:(fullCycleType z'+{oL z p})+{oL z p+2} =
       (fullCycleType z+{c_new,oL z p+2 - c_new})+{oL z p+2}:=by
     calc (fullCycleType z'+{oL z p})+{oL z p+2}
         = (fullCycleType z'+{oL z p+2})+{oL z p}:=by ac_rfl
       _=(fullCycleType o + {c_new,oL z p+2 - c_new})+{oL z p}:=by rw [aw]
       _=(fullCycleType o + {oL z p})+{c_new,oL z p+2 - c_new}:=by ac_rfl
       _=(fullCycleType z+{oL z p+2})+{c_new,oL z p+2 - c_new}:=by rw [bx]
       _=(fullCycleType z+{c_new,oL z p+2 - c_new})+{oL z p+2}:=by ac_rfl
   exact add_right_cancel bc
 refine ⟨x',y',z',ι,a,b,ba,bw,c8,c9,ca,cb,bs,c0,
   bi,b8,b7,as,au,b1,b2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro i hi
   have h:=(ao (i+1) (by omega)).2
   rwa [a3 i (by omega)] at h
 · intro i hi1 cg
   have h:=(a6 (i+1 - c_new) (by omega)).2
   rw [show c_new+(i+1 - c_new)=i+1 by omega,a3 i cg] at h
   exact bq.symm.trans h
 · intro v
   exact ⟨_v x (swap 0 1) v,_o x (swap 0 1) v,
     fun w => _h x (swap 0 1) v w⟩
 · exact a5
 · intro v hv;exact ⟨(a0 v hv).1,(a0 v hv).2.1⟩
 · intro v hv;have bd : ¬ l.SameCycle (ι p) (ι v):=fun h => hv ((_h z (swap 0 1) p v).mp h);have be : ¬ l.SameCycle b (ι v):=fun h => _g z (swap 0 1) v 1 h.symm
   have bt : ¬ o.SameCycle (ι p) (ι v):=by
     intro h;rcases (_t l a2 (ι v)).mp h with ha | hb
     · exact bd ha
     · exact be hb
   have bm : ¬ o.SameCycle a (ι v):=fun h => bt (av.trans h);rcases ap (ι v) bm with ⟨c4,cp,cq,c5,_⟩;refine ⟨cp,fun h => cq (bq.trans h),?_,fun w => ?_⟩
   · rw [c4,_a3 l bd be,a1 v]
   · rw [c5 (ι w),_V l bd be,ag v w]
 · intro w;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective w
   cases s with
   | inl v => exact Or.inr (Or.inr ⟨v,rfl⟩)
   | inr j =>
     fin_cases j
     · exact Or.inl rfl
     · exact Or.inr (Or.inl rfl)
 · intro v
   exact ⟨fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h),
     fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)⟩
 · intro bp v ch
   have bo:q=p:=by simp [q,bp]
   have b5 : ι (z v)≠ ι p:=fun heq => ch (ι.injective heq);have bg : ι (z v)≠ b:=fun heq => Sum.inl_ne_inr (finSumFinEquiv.injective heq);have c1 : ι (z v)≠ a:=fun heq => Sum.inl_ne_inr (finSumFinEquiv.injective heq);change swap (ι q) a (swap (ι p) b (l (ι v))) = ι (z v);rw [bo,ac v,swap_apply_of_ne_of_ne b5 bg,swap_apply_of_ne_of_ne b5 c1]
private lemma _ac {d : ℕ} {x y z:Perm (Fin d)}
   (f:x * y * z=1) (l:Transitive x y z)
   (p:Fin d) (c_new : ℕ) (n:1≤ c_new) (hc2:c_new≤ oL z p+1)
   (e:y.SameCycle p ((z ^ (c_new - 1)) p)) :
   ∃ (x' y' z':Perm (Fin (d+2))) (ι : Fin d ↪ Fin (d+2)) (a b:Fin (d+2)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     a≠ b∧x' a=b∧x' b=a ∧
     fullCycleType x'=fullCycleType x+{2} ∧
     fullCycleType y'+{oL y p}=fullCycleType y+{oL y p+2} ∧
     fullCycleType z'+{oL z p}=fullCycleType z+{c_new,oL z p+2 - c_new} ∧
     ¬ z'.SameCycle a b∧oL z' a=c_new∧oL z' b=oL z p+2 - c_new ∧
     y'.SameCycle (ι p) a∧y'.SameCycle (ι p) b∧oL y' a=oL y p+2∧oL y' b=oL y p+2 ∧
     (∀ i : ℕ,i < c_new - 1→ z'.SameCycle a (ι ((z ^ i) p))) ∧
     (∀ i : ℕ,c_new - 1≤ i→ i < oL z p→ z'.SameCycle b (ι ((z ^ i) p))) ∧
     (∀ v:Fin d,x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,y.SameCycle p v→ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y p+2) ∧
     (∀ v:Fin d,¬ y.SameCycle p v→ ¬ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y v) ∧
     (∀ v:Fin d,¬ z.SameCycle p v→ ¬ z'.SameCycle a (ι v) ∧ ¬ z'.SameCycle b (ι v) ∧
       oL z' (ι v)=oL z v∧(∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)) ∧
     (∀ w:Fin (d+2),w=a∨w=b ∨ ∃ v:Fin d,ι v=w) ∧
     (∀ v:Fin d,ι v≠ a ∧ ι v≠ b) ∧
     (c_new=1→ ∀ v:Fin d,z v≠ p→ z' (ι v) = ι (z v)):=by
 by_cases o:c_new≤ oL z p
 · exact _aD f l p c_new n o e
 · have j:c_new=oL z p+1:=by omega
   have k:1≤ oL z p:=_aF z p
   rcases _aD f l p 1 le_rfl k (by simpa using SameCycle.refl y p) with
     ⟨x',y',z',ι,a0,b0,h1,h2,q,r,s,t,u,m,a1,a2,a3,
       hypa,hypb,hoya,hoyb,_,hzb_arc,hx_p,hy_s,hy_n,hz_n,hcover,hne_ab,_⟩
   refine ⟨x',y',z',ι,b0,a0,h1,h2,q.symm,s,r,t,u,?_,
     fun h => a1 h.symm,?_,?_,hypb,hypa,hoyb,hoya,?_,?_,hx_p,hy_s,hy_n,
     fun v hv => ⟨(hz_n v hv).2.1,(hz_n v hv).1,(hz_n v hv).2.2⟩,
     fun w => by rcases hcover w with rfl | rfl | ⟨v,rfl⟩ <;> tauto,
     fun v => ⟨(hne_ab v).2,(hne_ab v).1⟩,
     fun hc1' => by omega⟩
   · rw [j,show oL z p+2 - (oL z p+1)=1 by omega]
     rw [show oL z p+2 - 1=oL z p+1 by omega] at m
     have g:({1,oL z p+1}:Multiset ℕ)={oL z p+1,1}:=Multiset.cons_swap 1 (oL z p+1) 0
     rwa [g] at m
   · rw [a3,j];omega
   · rw [a2,j];omega
   · intro i hi
     exact hzb_arc i (by omega) (by omega)
   · intro i hi1 hi2;omega
private lemma _bF {d : ℕ} {x y z:Perm (Fin d)}
   (f:x * y * z=1) (g:Transitive x y z)
   (p:Fin d) (c_new : ℕ) (h:1≤ c_new) (j:c_new≤ oL z p+1)
   (e:y.SameCycle p ((z ^ (c_new - 1)) p)) :
   ∃ (x' y' z':Perm (Fin (d+2))) (ι : Fin d ↪ Fin (d+2)) (a b:Fin (d+2)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     a≠ b∧x' a=b∧x' b=a ∧
     fullCycleType x'=fullCycleType x+{2} ∧
     fullCycleType y'+{oL y p}=fullCycleType y+{oL y p+2} ∧
     fullCycleType z'+{oL z p}=fullCycleType z+{c_new,oL z p+2 - c_new} ∧
     ¬ z'.SameCycle a b∧oL z' a=c_new∧oL z' b=oL z p+2 - c_new ∧
     y'.SameCycle (ι p) a∧y'.SameCycle (ι p) b∧oL y' a=oL y p+2∧oL y' b=oL y p+2 ∧
     (∀ i : ℕ,i < c_new - 1→ z'.SameCycle a (ι ((z ^ i) p))) ∧
     (∀ i : ℕ,c_new - 1≤ i→ i < oL z p→ z'.SameCycle b (ι ((z ^ i) p))) ∧
     (∀ v:Fin d,x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,y.SameCycle p v→ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y p+2) ∧
     (∀ v:Fin d,¬ y.SameCycle p v→ ¬ y'.SameCycle (ι p) (ι v)∧oL y' (ι v)=oL y v) ∧
     (∀ v:Fin d,¬ z.SameCycle p v→ ¬ z'.SameCycle a (ι v) ∧ ¬ z'.SameCycle b (ι v) ∧
       oL z' (ι v)=oL z v∧(∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 rcases _ac f g p c_new h j e with
   ⟨x',y',z',ι,a,b,h1,h2,h3,h4,h5,h6,h7,h8,h9,k,l,m,n,o,q,
     h16,h17,h18,h19,h20,h21,_,_,_⟩
 exact ⟨x',y',z',ι,a,b,h1,h2,h3,h4,h5,h6,h7,h8,h9,k,l,m,n,o,q,
   h16,h17,h18,h19,h20,h21⟩
private lemma _aE {d : ℕ} {x y z:Perm (Fin d)}
   (bt:x * y * z=1) (cm:Transitive x y z)
   (u:Fin d) (c3:x u≠ u) :
   ∃ (x' y' z':Perm (Fin (d+2))) (ι : Fin d ↪ Fin (d+2))
     (f_map:Fin d→ Fin (d+2)) (a b:Fin (d+2)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     x' (ι u)=a∧x' a = ι u∧a≠ ι u ∧
     fullCycleType x'=fullCycleType x+{2} ∧
     fullCycleType y'=fullCycleType y+{2} ∧
     (∀ v:Fin d,oL y' (ι v)=oL y v ∧
       (∀ w:Fin d,y'.SameCycle (ι v) (ι w)↔y.SameCycle v w)) ∧
     (∀ v:Fin d,f_map v≠ ι u∧f_map v≠ a∧x' (f_map v)=f_map (x v) ∧
       oL x' (f_map v)=oL x v ∧ ¬ x'.SameCycle (ι u) (f_map v) ∧
       (∀ w:Fin d,x'.SameCycle (f_map v) (f_map w)↔x.SameCycle v w)) ∧
     f_map u=b∧(∀ v:Fin d,v≠ u→ f_map v = ι v) ∧
     z'.SameCycle (ι u) b∧z'.SameCycle (ι (x u)) a ∧
     (z.SameCycle u (x u) →
       fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+2} ∧
       z'.SameCycle (ι u) a∧oL z' (ι u)=oL z u+2 ∧
       (∀ v:Fin d,z.SameCycle u v→ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z u+2) ∧
       (∀ v:Fin d,¬ z.SameCycle u v→ ¬ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z v ∧
         (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w))) ∧
     (¬ z.SameCycle u (x u) →
       fullCycleType z'+{oL z u,oL z (x u)}=fullCycleType z+{oL z u+1,oL z (x u)+1} ∧
       ¬ z'.SameCycle (ι u) (ι (x u)) ∧ ¬ z'.SameCycle (ι u) a ∧
       oL z' (ι u)=oL z u+1∧oL z' (ι (x u))=oL z (x u)+1∧oL z' a=oL z (x u)+1 ∧
       (∀ v:Fin d,z.SameCycle u v→ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z u+1) ∧
       (∀ v:Fin d,z.SameCycle (x u) v→ z'.SameCycle (ι (x u)) (ι v)∧oL z' (ι v)=oL z (x u)+1) ∧
       (∀ v:Fin d,¬ z.SameCycle u v→ ¬ z.SameCycle (x u) v →
         ¬ z'.SameCycle (ι u) (ι v) ∧ ¬ z'.SameCycle (ι (x u)) (ι v) ∧
         oL z' (ι v)=oL z v∧(∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w))):=by
 let ι : Fin d ↪ Fin (d+2) :=
   ⟨fun i => finSumFinEquiv (Sum.inl i),fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
 let a:Fin (d+2):=finSumFinEquiv (Sum.inr (0:Fin 2));let b:Fin (d+2):=finSumFinEquiv (Sum.inr (1:Fin 2));let sb:=swap (ι u) b;let a9 := _e x (1:Perm (Fin 2));let a2 := sb * a9 * sb;let x':=swap (ι u) a * a2;let y':=_e y (swap (0:Fin 2) 1);let l := _e z (1:Perm (Fin 2));let e := l * sb;let z':=e * swap (ι (x u)) a;let f_map:Fin d→ Fin (d+2):=fun v => sb (ι v)
 have bs:a≠ b:=fun h => by
   have:(0:Fin 2)=1:=Sum.inr.inj (finSumFinEquiv.injective h)
   exact absurd this (by decide)
 have f : ∀ v:Fin d,a≠ ι v:=fun v h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have t : ∀ v:Fin d,b≠ ι v:=fun v h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have b2 : ι (x u)≠ ι u:=fun h => c3 (ι.injective h)
 have as:a2 (ι u) = ι u:=by
   change sb (a9 (sb (ι u))) = ι u;rw [swap_apply_left]
   have c4:a9 b=b:=by
     change _e x 1 (finSumFinEquiv (Sum.inr 1))=finSumFinEquiv (Sum.inr 1);rw [_F];rfl
   rw [c4,swap_apply_right]
 have b3:a2 a=a:=by
   change sb (a9 (sb a))=a;rw [swap_apply_of_ne_of_ne (f u) bs]
   have c5:a9 a=a:=by
     change _e x 1 (finSumFinEquiv (Sum.inr 0))=finSumFinEquiv (Sum.inr 0);rw [_F];rfl
   rw [c5,swap_apply_of_ne_of_ne (f u) bs]
 have be:x' (ι u)=a:=by
   change swap (ι u) a (a2 (ι u))=a;rw [as,swap_apply_left]
 have bf:x' a = ι u:=by
   change swap (ι u) a (a2 a) = ι u;rw [b3,swap_apply_right]
 have b4:f_map u=b:=swap_apply_left (ι u) b
 have aa : ∀ v:Fin d,v≠ u→ f_map v = ι v:=fun v hv =>
   swap_apply_of_ne_of_ne (fun h => hv (ι.injective h)) (t v).symm
 have ad : ∀ v:Fin d,f_map v≠ ι u:=by
   intro v
   by_cases hv:v=u
   · subst hv;rw [b4];exact t v
   · rw [aa v hv];exact fun h => hv (ι.injective h)
 have ae : ∀ v:Fin d,f_map v≠ a:=by
   intro v
   by_cases hv:v=u
   · subst hv;rw [b4];exact bs.symm
   · rw [aa v hv];exact (f v).symm
 have b7 : ∀ v:Fin d,a9 (ι v) = ι (x v):=fun v => _v x 1 v;have b1 : ∀ v:Fin d,oL a9 (ι v)=oL x v:=fun v => _o x 1 v
 have al : ∀ v w:Fin d,a9.SameCycle (ι v) (ι w)↔x.SameCycle v w :=
   fun v w => _h x 1 v w
 have a6 : ∀ v:Fin d,y' (ι v) = ι (y v):=fun v => _v y (swap 0 1) v;have af : ∀ v:Fin d,l (ι v) = ι (z v):=fun v => _v z 1 v;have a0 : ∀ v:Fin d,oL l (ι v)=oL z v:=fun v => _o z 1 v
 have a3 : ∀ v w:Fin d,l.SameCycle (ι v) (ι w)↔z.SameCycle v w :=
   fun v w => _h z 1 v w
 have b8 : ∀ w:Fin (d+2),sb (sb w)=w:=fun w => by
   rw [← Perm.mul_apply,swap_mul_self];rfl
 have bu : ∀ v:Fin d,a2 (f_map v)=f_map (x v):=by
   intro v;change sb (a9 (sb (sb (ι v))))=sb (ι (x v));rw [b8,b7]
 have au : ∀ v:Fin d,x' (f_map v)=f_map (x v):=by
   intro v;change swap (ι u) a (a2 (f_map v))=f_map (x v);rw [bu,swap_apply_of_ne_of_ne (ad (x v)) (ae (x v))]

 have c6 : ∀ v:Fin d,y (z v)=x⁻¹ v:=by
   intro v
   have h1:x (y (z v))=v:=by
     have:=congrArg (fun p:Perm (Fin d) => p v) bt;simpa [Perm.mul_apply] using this
   exact (Perm.eq_inv_iff_eq).mpr h1
 have bv:y' a=b:=by
   change _e y (swap 0 1) (finSumFinEquiv (Sum.inr 0))=finSumFinEquiv (Sum.inr 1);rw [_F];rfl
 have bg:y' b=a:=by
   change _e y (swap 0 1) (finSumFinEquiv (Sum.inr 1))=finSumFinEquiv (Sum.inr 0);rw [_F];rfl
 have b5:l a=a:=by
   change _e z 1 (finSumFinEquiv (Sum.inr 0))=finSumFinEquiv (Sum.inr 0);rw [_F];rfl
 have bh:l b=b:=by
   change _e z 1 (finSumFinEquiv (Sum.inr 1))=finSumFinEquiv (Sum.inr 1);rw [_F];rfl
 have bi:x' * y' * z'=1:=by
   apply Equiv.ext;intro w;change x' (y' (z' w))=w;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective w
   cases s with
   | inr j =>
     fin_cases j
     · change x' (y' (l (sb (swap (ι (x u)) a a))))=a
       rw [swap_apply_right,swap_apply_of_ne_of_ne b2 (t (x u)).symm,
         af,a6,c6,_P,be]
     · change x' (y' (l (sb (swap (ι (x u)) a b))))=b
       rw [swap_apply_of_ne_of_ne (t (x u)) bs.symm,swap_apply_right,
         af,a6,c6]
       have ab:x⁻¹ u≠ u:=fun h => c3 ((Perm.inv_eq_iff_eq).mp h).symm;rw [← aa (x⁻¹ u) ab,au,_p,b4]
   | inl v =>
     by_cases ce:v=u
     · subst ce;change x' (y' (l (sb (swap (ι (x v)) a (ι v))))) = ι v
       rw [swap_apply_of_ne_of_ne b2.symm (f v).symm,swap_apply_left,
         bh,bg,bf]
     · by_cases br:v=x u
       · subst br;change x' (y' (l (sb (swap (ι (x u)) a (ι (x u)))))) = ι (x u)
         rw [swap_apply_left,swap_apply_of_ne_of_ne (f u) bs,b5,bv,
           ← b4,au,aa (x u) c3]
       · change x' (y' (l (sb (swap (ι (x u)) a (ι v))))) = ι v;have h1 : ι v≠ ι (x u):=fun h => br (ι.injective h);have h2 : ι v≠ ι u:=fun h => ce (ι.injective h)
         rw [swap_apply_of_ne_of_ne h1 (f v).symm,
           swap_apply_of_ne_of_ne h2 (t v).symm,
           af,a6,c6]
         have ab:x⁻¹ v≠ u:=fun h => br (by rw [← h,_p])
         rw [← aa (x⁻¹ v) ab,au,_p,aa v ce]

 have c7:fullCycleType a2 = fullCycleType x+{1,1}:=by
   have bj:sb⁻¹ = sb:=swap_inv (ι u) b
   have av:a2 = sb * a9 * sb⁻¹ := by rw [bj]
   rw [av,_ak,_k,_a8]
 have aw : ¬ a2.SameCycle (ι u) a:=by
   rw [_R as];exact (f u).symm
 have c8:fullCycleType x'=fullCycleType x+{2}:=by
   have h:=_M a2 aw;rw [c7,(_x a2 (ι u)).mpr as,(_x a2 a).mpr b3] at h;simpa [add_assoc,add_comm] using h
 have c9:fullCycleType y'=fullCycleType y+{2}:=by
   rw [_k,_Y]

 have aj : ∀ v:Fin d,f_map v≠ ι u∧f_map v≠ a∧x' (f_map v)=f_map (x v) ∧
     oL x' (f_map v)=oL x v ∧ ¬ x'.SameCycle (ι u) (f_map v) ∧
     (∀ w:Fin d,x'.SameCycle (f_map v) (f_map w)↔x.SameCycle v w):=by
   intro v
   have bw : ¬ a2.SameCycle (ι u) (f_map v):=by
     rw [_R as];exact (ad v).symm
   have ca : ¬ a2.SameCycle a (f_map v):=by
     rw [_R b3];exact (ae v).symm
   have bj:sb⁻¹ = sb:=swap_inv (ι u) b
   have av:a2 = sb * a9 * sb⁻¹ := by rw [bj]
   refine ⟨ad v,ae v,au v,?_,?_,fun w => ?_⟩
   · rw [_a3 a2 bw ca,av,_cq,b1 v]
   · intro hsc;rcases (_t a2 aw (f_map v)).mp hsc with h1 | h2
     · exact bw h1
     · exact ca h2
   · rw [_V a2 bw ca,av,_aG,al v w]

 have r : ¬ l.SameCycle (ι u) b:=_g z 1 u 1;have ax:oL l b=1:=(_x l b).mpr bh;have c2:oL l a=1:=(_x l a).mpr b5
 have bx:fullCycleType e + {oL z u}=fullCycleType z+{oL z u+1}+{1}:=by
   have h:=_n l r;rw [show l = _e z 1 from rfl] at h;rw [_k,_a8] at h
   rw [show oL (_e z 1) (ι u)=oL z u from a0 u,
     show oL (_e z 1) b=1 from ax] at h
   have bz:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;have cn:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [bz,cn] at h
   have h1:(fullCycleType e + {oL z u})+{1}=(fullCycleType z+{oL z u+1}+{1})+{1}:=by
     calc (fullCycleType e + {oL z u})+{1}
         = fullCycleType e + ({oL z u}+{1}):=by ac_rfl
       _=fullCycleType z+({1}+{1})+{oL z u+1}:=h
       _=(fullCycleType z+{oL z u+1}+{1})+{1}:=by ac_rfl
   exact add_right_cancel h1
 have a1:e a=a:=by
   change l (sb a)=a;rw [swap_apply_of_ne_of_ne (f u) bs,b5]
 have m : ¬ e.SameCycle (ι (x u)) a:=by
   intro h;have h':=(_R a1).mp h.symm;exact f (x u) h'
 have a7:oL e a=1:=(_x e a).mpr a1
 have bk:e.SameCycle (ι u) b :=
   (_d l r b).mpr (Or.inr (SameCycle.refl _ b))
 have o : ∀ v w:Fin d,z.SameCycle v w→ e.SameCycle (ι v) (ι w):=by
   intro v w ck
   by_cases hv:z.SameCycle u v
   · have hw:z.SameCycle u w:=hv.trans ck;have h1:=(_d l r (ι v)).mpr (Or.inl ((_h z 1 u v).mpr hv));have h2:=(_d l r (ι w)).mpr (Or.inl ((_h z 1 u w).mpr hw));exact h1.symm.trans h2
   · have b9 : ¬ l.SameCycle (ι u) (ι v):=fun h => hv ((_h z 1 u v).mp h);have ba : ¬ l.SameCycle b (ι v):=fun h => _g z 1 v 1 h.symm;exact (_j l b9 ba).mpr ((_h z 1 v w).mpr ck)
 have n : ∀ p q:Fin (d+2),e.SameCycle p q→ z'.SameCycle p q:=by
   intro p q cg
   by_cases hp:e.SameCycle (ι (x u)) p
   · have hq:e.SameCycle (ι (x u)) q:=hp.trans cg;have h1:=(_d e m p).mpr (Or.inl hp);have h2:=(_d e m q).mpr (Or.inl hq);exact h1.symm.trans h2
   · by_cases cf:e.SameCycle a p
     · have co:e.SameCycle a q:=cf.trans cg;have h1:=(_d e m p).mpr (Or.inr cf);have h2:=(_d e m q).mpr (Or.inr co);exact h1.symm.trans h2
     · exact (_j e hp cf).mpr cg
 have am:z'.SameCycle (ι u) b:=n _ _ bk
 have a8:z'.SameCycle (ι (x u)) a :=
   (_d e m a).mpr (Or.inr (SameCycle.refl _ a))

 have cb:Transitive x' y' z':=by
   rw [_B bi];set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d+2))))
   have ay:y' ∈ G:=subset_closure (by simp)
   have ag:z' ∈ G:=subset_closure (by simp)
   have bb : ∀ v:Fin d,∃ g ∈ G,g (ι v) = ι (z v):=by
     intro v
     have hsc:z'.SameCycle (ι v) (ι (z v)) :=
       n _ _ (o v (z v) ⟨1,by simp⟩)
     rcases hsc with ⟨k,hk⟩;exact ⟨z' ^ k,zpow_mem G ag k,hk⟩
   have an : ∀ v w:Fin d,∃ g ∈ G,g (ι v) = ι w:=by
     intro v w;rcases (_B bt).mp cm v w with ⟨g0,cr,rfl⟩
     induction cr using closure_induction generalizing v with
     | mem s hs =>
       simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with cs | ct
       · rw [cs];exact ⟨y',ay,a6 v⟩
       · rw [ct];exact bb v
     | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
     | mul g1 g2 _ _ ih1 ih2 =>
       rcases ih2 v with ⟨k2,cu,ci⟩;rcases ih1 (g2 v) with ⟨k1,cv,cj⟩
       exact ⟨k1 * k2,Subgroup.mul_mem G cv cu,by rw [Perm.mul_apply,ci,cj];rfl⟩
     | inv g _ ih =>
       rcases ih (g⁻¹ v) with ⟨k,hk,cl⟩;rw [_p] at cl;exact ⟨k⁻¹,Subgroup.inv_mem G hk,(Perm.inv_eq_iff_eq).mpr cl.symm⟩
   have ak : ∀ w:Fin (d+2),∃ g ∈ G,g (ι u)=w:=by
     intro w;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective w
     cases s with
     | inl v => exact an u v
     | inr j =>
       fin_cases j
       · rcases am with ⟨k,hk⟩
         exact ⟨y' * z' ^ k,Subgroup.mul_mem G ay (zpow_mem G ag k),by
           rw [Perm.mul_apply,hk,bg];rfl⟩
       · rcases am with ⟨k,hk⟩;exact ⟨z' ^ k,zpow_mem G ag k,hk⟩
   intro p q;rcases ak p with ⟨gp,cw,hp⟩;rcases ak q with ⟨gq,cx,hq⟩
   exact ⟨gq * gp⁻¹,Subgroup.mul_mem G cx (Subgroup.inv_mem G cw),by
     rw [Perm.mul_apply,← hp,_P,hq]⟩
 have az:oL e (ι u)=oL z u+1:=by
   rw [_L l r,a0 u,ax]
 refine ⟨x',y',z',ι,f_map,a,b,bi,cb,be,bf,f u,c8,c9,
   fun v => ⟨_o y (swap 0 1) v,fun w => _h y (swap 0 1) v w⟩,
   aj,b4,aa,am,a8,?_,?_⟩
 ·
   intro c0;have ah:e.SameCycle (ι u) (ι (x u)):=o u (x u) c0
   have a4:oL e (ι (x u))=oL z u+1:=by
     rw [← _b ah,az]
   have bl:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+2}:=by
     have h:=_n e m;rw [a4,a7] at h;have bz:({oL z u+1,1}:Multiset ℕ)={oL z u+1}+{1}:=rfl;rw [bz] at h
     have bm:(fullCycleType z'+{oL z u})+({oL z u+1}+{1}) =
         (fullCycleType z+{oL z u+2})+({oL z u+1}+{1}):=by
       calc (fullCycleType z'+{oL z u})+({oL z u+1}+{1})
           = (fullCycleType z'+({oL z u+1}+{1}))+{oL z u}:=by ac_rfl
         _=(fullCycleType e + {oL z u+1+1})+{oL z u}:=by rw [h]
         _=(fullCycleType e + {oL z u})+{oL z u+2}:=by
               rw [show oL z u+1+1=oL z u+2 by omega];ac_rfl
         _=(fullCycleType z+{oL z u+1}+{1})+{oL z u+2}:=by rw [bx]
         _=(fullCycleType z+{oL z u+2})+({oL z u+1}+{1}):=by ac_rfl
     exact add_right_cancel bm
   have ai:z'.SameCycle (ι u) (ι (x u)):=n _ _ ah;have bn:z'.SameCycle (ι u) a:=ai.trans a8
   have a5:oL z' (ι u)=oL z u+2:=by
     rw [_b ai,_L e m,a4,a7]
   refine ⟨bl,bn,a5,?_,?_⟩
   · intro v hv;have hsc:z'.SameCycle (ι u) (ι v):=n _ _ (o u v hv)
     exact ⟨hsc,by rw [← _b hsc,a5]⟩
   · intro v hv;have b9 : ¬ l.SameCycle (ι u) (ι v):=fun h => hv ((a3 u v).mp h);have ba : ¬ l.SameCycle b (ι v):=fun h => _g z 1 v 1 h.symm
     have cc : ¬ e.SameCycle (ι u) (ι v):=by
       intro h;rcases (_d l r (ι v)).mp h with h1 | h2
       · exact b9 h1
       · exact ba h2
     have ao : ¬ e.SameCycle (ι (x u)) (ι v):=fun h => cc (ah.trans h)
     have bo : ¬ e.SameCycle a (ι v):=by
       rw [_R a1];exact f v
     have cd : ¬ z'.SameCycle (ι u) (ι v):=by
       intro h;have h':z'.SameCycle (ι (x u)) (ι v):=ai.symm.trans h;rcases (_d e m (ι v)).mp h' with h1 | h2
       · exact ao h1
       · exact bo h2
     refine ⟨cd,?_,fun w => ?_⟩
     · rw [_r e ao bo,_r l b9 ba,a0 v]
     · rw [_j e ao bo,_j l b9 ba,
         a3 v w]
 ·
   intro c1
   have ap : ¬ l.SameCycle (ι u) (ι (x u)):=fun h =>
     c1 ((a3 u (x u)).mp h)
   have aq : ¬ l.SameCycle b (ι (x u)):=fun h =>
     _g z 1 (x u) 1 h.symm
   have ar : ¬ e.SameCycle (ι u) (ι (x u)):=by
     intro h;rcases (_d l r (ι (x u))).mp h with h1 | h2
     · exact ap h1
     · exact aq h2
   have a4:oL e (ι (x u))=oL z (x u):=by
     rw [_r l ap aq,a0 (x u)]
   have bl:fullCycleType z'+{oL z u,oL z (x u)} =
       fullCycleType z+{oL z u+1,oL z (x u)+1}:=by
     have h:=_n e m;rw [a4,a7] at h;have bz:({oL z (x u),1}:Multiset ℕ)={oL z (x u)}+{1}:=rfl;have cp:({oL z u,oL z (x u)}:Multiset ℕ)={oL z u}+{oL z (x u)}:=rfl
     have cq:({oL z u+1,oL z (x u)+1}:Multiset ℕ) =
         {oL z u+1}+{oL z (x u)+1}:=rfl
     rw [bz] at h;rw [cp,cq]
     have bm:(fullCycleType z'+({oL z u}+{oL z (x u)}))+{1} =
         (fullCycleType z+({oL z u+1}+{oL z (x u)+1}))+{1}:=by
       calc (fullCycleType z'+({oL z u}+{oL z (x u)}))+{1}
           = (fullCycleType z'+({oL z (x u)}+{1}))+{oL z u}:=by ac_rfl
         _=(fullCycleType e + {oL z (x u)+1})+{oL z u}:=by rw [h]
         _=(fullCycleType e + {oL z u})+{oL z (x u)+1}:=by ac_rfl
         _=(fullCycleType z+{oL z u+1}+{1})+{oL z (x u)+1}:=by rw [bx]
         _=(fullCycleType z+({oL z u+1}+{oL z (x u)+1}))+{1}:=by ac_rfl
     exact add_right_cancel bm
   have b6 : ¬ e.SameCycle a (ι u):=by
     rw [_R a1];exact f u
   have b0 : ¬ z'.SameCycle (ι u) (ι (x u)):=by
     intro h;rcases (_d e m (ι u)).mp h.symm with h1 | h2
     · exact ar h1.symm
     · exact b6 h2
   have bp : ¬ z'.SameCycle (ι u) a:=fun h => b0 (h.trans a8.symm)
   have a5:oL z' (ι u)=oL z u+1:=by
     rw [_r e (fun h => ar h.symm) b6,az]
   have ac:oL z' (ι (x u))=oL z (x u)+1:=by
     rw [_L e m,a4,a7]
   have bc:oL z' a=oL z (x u)+1:=by
     rw [← _b a8,ac]
   refine ⟨bl,b0,bp,a5,ac,bc,?_,?_,?_⟩
   · intro v hv;have hsc:z'.SameCycle (ι u) (ι v):=n _ _ (o u v hv)
     exact ⟨hsc,by rw [← _b hsc,a5]⟩
   · intro v hv;have hsc:z'.SameCycle (ι (x u)) (ι v):=n _ _ (o (x u) v hv)
     exact ⟨hsc,by rw [← _b hsc,ac]⟩
   · intro v bw ch;have b9 : ¬ l.SameCycle (ι u) (ι v):=fun h => bw ((_h z 1 u v).mp h);have ba : ¬ l.SameCycle b (ι v):=fun h => _g z 1 v 1 h.symm
     have cc : ¬ e.SameCycle (ι u) (ι v):=by
       intro h;rcases (_d l r (ι v)).mp h with h1 | h2
       · exact b9 h1
       · exact ba h2
     have ao : ¬ e.SameCycle (ι (x u)) (ι v):=by
       intro h;have h0:=(_j l ap aq).mp h;exact ch ((_h z 1 (x u) v).mp h0)
     have bo : ¬ e.SameCycle a (ι v):=by
       rw [_R a1];exact f v
     have bq : ¬ z'.SameCycle (ι u) (ι v):=by
       intro h
       have h':e.SameCycle (ι u) (ι v) :=
         (_j e (fun hc => ar hc.symm) b6).mp h
       exact cc h'
     have bd : ¬ z'.SameCycle (ι (x u)) (ι v):=by
       intro h;rcases (_d e m (ι v)).mp h with h1 | h2
       · exact ao h1
       · exact bo h2
     refine ⟨bq,bd,?_,fun w => ?_⟩
     · rw [_r e ao bo,_r l b9 ba,a0 v]
     · rw [_j e ao bo,_j l b9 ba,
         a3 v w]
private lemma _ah {d : ℕ} {x y z:Perm (Fin d)}
   (a4:x * y * z=1) (au:Transitive x y z)
   (u:Fin d) (ax:x u≠ u) (k:z.SameCycle u (x u)) (t : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+2 * t))) (ι : Fin d ↪ Fin (d+2 * t))
     (f_map:Fin d→ Fin (d+2 * t)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate t 2 ∧
     fullCycleType y'=fullCycleType y+Multiset.replicate t 2 ∧
     fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+2 * t} ∧
     oL z' (ι u)=oL z u+2 * t ∧
     (∀ v:Fin d,oL y' (ι v)=oL y v ∧
       (∀ w:Fin d,y'.SameCycle (ι v) (ι w)↔y.SameCycle v w)) ∧
     (∀ v:Fin d,x.SameCycle u v →
       oL x' (f_map v)=oL x u∧x'.SameCycle (f_map u) (f_map v)∧z'.SameCycle (ι v) (f_map v)) ∧
     (∀ v:Fin d,¬ x.SameCycle u v→ x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,z.SameCycle u v→ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z u+2 * t) ∧
     (∀ v:Fin d,¬ z.SameCycle u v→ ¬ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z v ∧
       (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 induction t generalizing d x y z u with
 | zero =>
   refine ⟨x,y,z,Function.Embedding.refl _,id,a4,au,by simp,by simp,by simp,by simp,
     fun _ => ⟨rfl,fun _ => Iff.rfl⟩,
     fun v hv => ⟨(_b hv).symm,hv,SameCycle.refl _ _⟩,
     fun _ _ => ⟨rfl,rfl,fun _ => Iff.rfl⟩,
     fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun _ hv => ⟨hv,rfl,fun _ => Iff.rfl⟩⟩
 | succ t ih =>
   rcases _aE a4 au u ax with
     ⟨x1,y1,z1,ι1,f1,a1,b1,a7,am,n,_,s,an,ao,o,
       hf1_p,hf1_u,hf1_ne,hz1_ub,_,hsame1,_⟩
   rcases hsame1 k with ⟨ap,a0,f,a8,a9⟩
   have i:x1 (ι1 u)≠ ι1 u:=by rw [n];exact s
   have g:z1.SameCycle (ι1 u) (x1 (ι1 u)):=by rw [n];exact a0
   rcases ih a7 am (ι1 u) i g with
     ⟨x2,y2,z2,ι2,_,aa,aq,ar,as,ab,l,p,_,j,q,ac⟩
   have a5:(d+2)+2 * t=d+2 * (t+1):=by omega
   let e:=finCongr a5
   rcases _a2 a5 x2 y2 z2 with
     ⟨a2,ad,ae,af,ag,a3,b,a⟩
   let x':=e.permCongr x2;let y':=e.permCongr y2;let z':=e.permCongr z2;let ι : Fin d ↪ Fin (d+2 * (t+1)):=(ι1.trans ι2).trans e.toEmbedding;let f_map:Fin d→ Fin (d+2 * (t+1)):=fun v => e (ι2 (f1 v))
   have ah:fullCycleType x'=fullCycleType x+Multiset.replicate (t+1) 2:=by
     rw [ae,ar,an,replicate_succ,← _a]
     ac_rfl
   have ai:fullCycleType y'=fullCycleType y+Multiset.replicate (t+1) 2:=by
     rw [af,as,ao,replicate_succ,← _a]
     ac_rfl
   have aj:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+2 * (t+1)}:=by
     rw [ag];rw [f] at ab
     have ak:(fullCycleType z2+{oL z u})+{oL z u+2} =
         (fullCycleType z+{oL z u+2 * (t+1)})+{oL z u+2}:=by
       calc (fullCycleType z2+{oL z u})+{oL z u+2}
           = (fullCycleType z2+{oL z u+2})+{oL z u}:=by ac_rfl
         _=(fullCycleType z1+{oL z u+2+2 * t})+{oL z u}:=by rw [ab]
         _=(fullCycleType z1+{oL z u})+{oL z u+2+2 * t}:=by ac_rfl
         _=(fullCycleType z+{oL z u+2})+{oL z u+2+2 * t}:=by rw [ap]
         _=(fullCycleType z+{oL z u+2 * (t+1)})+{oL z u+2}:=by
               rw [show oL z u+2 * (t+1)=oL z u+2+2 * t by omega];ac_rfl
     exact add_right_cancel ak
   refine ⟨x',y',z',ι,f_map,a2 aa,ad aq,ah,ai,aj,?_,?_,?_,?_,?_,?_⟩
   · change oL z' (e (ι2 (ι1 u)))=_;rw [(b _).2.2,l,f];omega
   · intro v;refine ⟨?_,fun w => ?_⟩
     · change oL y' (e (ι2 (ι1 v)))=_;rw [(b _).2.1,(p (ι1 v)).1,(o v).1]
     · change y'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔_;rw [(a _ _).2.1,(p (ι1 v)).2 (ι1 w),(o v).2 w]
   · intro v hv;have h1:=hf1_p v;have h2:=j (f1 v) h1.2.2.2.2.1;have ay:=j (f1 u) (hf1_p u).2.2.2.2.1;refine ⟨?_,?_,?_⟩
     · change oL x' (e (ι2 (f1 v)))=oL x u;rw [(b _).1,h2.2.1,h1.2.2.2.1,← _b hv]
     · change x'.SameCycle (e (ι2 (f1 u))) (e (ι2 (f1 v)));rw [(a _ _).1,ay.2.2 (f1 v),(hf1_p u).2.2.2.2.2 v];exact hv
     · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (f1 v)));rw [(a _ _).2.2]
       by_cases av:v=u
       · subst av;rw [hf1_u];exact (q b1 hz1_ub).1
       · rw [hf1_ne v av]
   · intro v hv;have az:v≠ u:=fun h => hv (h ▸ SameCycle.refl x u)
     have a6:x v≠ u:=fun h => hv (h ▸ ⟨-1,by rw [zpow_neg_one];exact (Perm.inv_eq_iff_eq).mpr rfl⟩)
     have m:f1 v = ι1 v:=hf1_ne v az;have r:f1 (x v) = ι1 (x v):=hf1_ne (x v) a6;have h1:=hf1_p v;rw [m] at h1;have h2:=j (ι1 v) h1.2.2.2.2.1;refine ⟨?_,?_,fun w => ?_⟩
     · change x' (e (ι2 (ι1 v)))=e (ι2 (ι1 (x v)));rw [(a3 _).1,h2.1,h1.2.2.1,r]
     · change oL x' (e (ι2 (ι1 v)))=oL x v;rw [(b _).1,h2.2.1,h1.2.2.2.1]
     · change x'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔x.SameCycle v w;rw [(a _ _).1,h2.2.2 (ι1 w)]
       by_cases aw:w=u
       · subst aw;constructor
         · intro al;exact absurd al.symm h1.2.2.2.2.1
         · intro al;exact absurd al.symm hv
       · rw [← hf1_ne w aw,← m];exact (hf1_p v).2.2.2.2.2 w
   · intro v hv;have h1:=a8 v hv;have h2:=q (ι1 v) h1.1;refine ⟨?_,?_⟩
     · change z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 v)));exact (a _ _).2.2.mpr h2.1
     · change oL z' (e (ι2 (ι1 v)))=_;rw [(b _).2.2,h2.2,f];omega
   · intro v hv;have h1:=a9 v hv;have h2:=ac (ι1 v) h1.1;refine ⟨?_,?_,fun w => ?_⟩
     · change ¬ z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 v)));rw [(a _ _).2.2];exact h2.1
     · change oL z' (e (ι2 (ι1 v)))=_;rw [(b _).2.2,h2.2.1,h1.2.1]
     · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔_;rw [(a _ _).2.2,h2.2.2 (ι1 w),h1.2.2 w]
private lemma _ag {d : ℕ} {x y z:Perm (Fin d)}
   (a8:x * y * z=1) (az:Transitive x y z)
   (u:Fin d) (b3:x u≠ u) (k : ¬ z.SameCycle u (x u)) (t : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+2 * t))) (ι : Fin d ↪ Fin (d+2 * t))
     (f_map:Fin d→ Fin (d+2 * t)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate t 2 ∧
     fullCycleType y'=fullCycleType y+Multiset.replicate t 2 ∧
     fullCycleType z'+{oL z u,oL z (x u)}=fullCycleType z+{oL z u+t,oL z (x u)+t} ∧
     ¬ z'.SameCycle (ι u) (ι (x u)) ∧
     oL z' (ι u)=oL z u+t∧oL z' (ι (x u))=oL z (x u)+t ∧
     (∀ v:Fin d,oL y' (ι v)=oL y v ∧
       (∀ w:Fin d,y'.SameCycle (ι v) (ι w)↔y.SameCycle v w)) ∧
     (∀ v:Fin d,x.SameCycle u v →
       oL x' (f_map v)=oL x u∧x'.SameCycle (f_map u) (f_map v)∧z'.SameCycle (ι v) (f_map v)) ∧
     (∀ v:Fin d,¬ x.SameCycle u v→ x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,z.SameCycle u v→ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z u+t) ∧
     (∀ v:Fin d,z.SameCycle (x u) v→ z'.SameCycle (ι (x u)) (ι v)∧oL z' (ι v)=oL z (x u)+t) ∧
     (∀ v:Fin d,¬ z.SameCycle u v→ ¬ z.SameCycle (x u) v →
       ¬ z'.SameCycle (ι u) (ι v) ∧ ¬ z'.SameCycle (ι (x u)) (ι v) ∧
       oL z' (ι v)=oL z v∧(∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 induction t generalizing d x y z u with
 | zero =>
   refine ⟨x,y,z,Function.Embedding.refl _,id,a8,az,by simp,by simp,by simp,
     k,by simp,by simp,
     fun _ => ⟨rfl,fun _ => Iff.rfl⟩,
     fun v hv => ⟨(_b hv).symm,hv,SameCycle.refl _ _⟩,
     fun _ _ => ⟨rfl,rfl,fun _ => Iff.rfl⟩,
     fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun _ h1 h2 => ⟨h1,h2,rfl,fun _ => Iff.rfl⟩⟩
 | succ t ih =>
   rcases _aE a8 az u b3 with
     ⟨x1,y1,z1,ι1,f1,a1,b1,ab,ar,o,_,a3,as,au,a0,
       hf1_p,hf1_u,hf1_ne,hz1_ub,hz1_xua,_,hdiff1⟩
   rcases hdiff1 k with
     ⟨av,ac,p,g,ad,i,a4,q,ae⟩
   have n:x1 (ι1 u)≠ ι1 u:=by rw [o];exact a3
   have j : ¬ z1.SameCycle (ι1 u) (x1 (ι1 u)):=by rw [o];exact p
   rcases ih ab ar (ι1 u) n j with
     ⟨x2,y2,z2,ι2,_,af,aw,ax,ay,a5,l,r,m,
       hy2_p,_,hx2_n,hz2_su,hz2_sa,hz2_n⟩
   rw [o] at a5 l m hz2_sa hz2_n
   have a9:(d+2)+2 * t=d+2 * (t+1):=by omega
   let e:=finCongr a9
   rcases _a2 a9 x2 y2 z2 with
     ⟨a6,ag,ah,ai,aj,a7,b,a⟩
   let x':=e.permCongr x2;let y':=e.permCongr y2;let z':=e.permCongr z2;let ι : Fin d ↪ Fin (d+2 * (t+1)):=(ι1.trans ι2).trans e.toEmbedding;let f_map:Fin d→ Fin (d+2 * (t+1)):=fun v => e (ι2 (f1 v))
   have ak:fullCycleType x'=fullCycleType x+Multiset.replicate (t+1) 2:=by
     rw [ah,ax,as,replicate_succ,← _a]
     ac_rfl
   have al:fullCycleType y'=fullCycleType y+Multiset.replicate (t+1) 2:=by
     rw [ai,ay,au,replicate_succ,← _a]
     ac_rfl
   have am:fullCycleType z'+{oL z u,oL z (x u)} =
       fullCycleType z+{oL z u+(t+1),oL z (x u)+(t+1)}:=by
     rw [aj];rw [g,i] at a5
     have an:(fullCycleType z2+{oL z u,oL z (x u)})+{oL z u+1,oL z (x u)+1} =
         (fullCycleType z+{oL z u+(t+1),oL z (x u)+(t+1)}) +
           {oL z u+1,oL z (x u)+1}:=by
       calc (fullCycleType z2+{oL z u,oL z (x u)})+{oL z u+1,oL z (x u)+1}
           = (fullCycleType z2+{oL z u+1,oL z (x u)+1})+{oL z u,oL z (x u)}:=by ac_rfl
         _=(fullCycleType z1+{oL z u+1+t,oL z (x u)+1+t}) +
               {oL z u,oL z (x u)}:=by rw [a5]
         _=(fullCycleType z1+{oL z u,oL z (x u)}) +
               {oL z u+1+t,oL z (x u)+1+t}:=by ac_rfl
         _=(fullCycleType z+{oL z u+1,oL z (x u)+1}) +
               {oL z u+1+t,oL z (x u)+1+t}:=by rw [av]
         _=(fullCycleType z+{oL z u+(t+1),oL z (x u)+(t+1)}) +
               {oL z u+1,oL z (x u)+1}:=by
               rw [show oL z u+(t+1)=oL z u+1+t by omega,
                 show oL z (x u)+(t+1)=oL z (x u)+1+t by omega];ac_rfl
     exact add_right_cancel an
   have f:z2.SameCycle (ι2 a1) (ι2 (ι1 (x u))):=(hz2_sa (ι1 (x u)) hz1_xua.symm).1
   refine ⟨x',y',z',ι,f_map,a6 af,ag aw,ak,al,am,
     ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · change ¬ z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 (x u))));rw [(a _ _).2.2];exact fun h => l (h.trans f.symm)
   · change oL z' (e (ι2 (ι1 u)))=_;rw [(b _).2.2,r,g];omega
   · change oL z' (e (ι2 (ι1 (x u))))=_;rw [(b _).2.2,← _b f,m,i];omega
   · intro v;refine ⟨?_,fun w => ?_⟩
     · change oL y' (e (ι2 (ι1 v)))=_;rw [(b _).2.1,(hy2_p (ι1 v)).1,(a0 v).1]
     · change y'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔_;rw [(a _ _).2.1,(hy2_p (ι1 v)).2 (ι1 w),(a0 v).2 w]
   · intro v hv;have h1:=hf1_p v;have h2:=hx2_n (f1 v) h1.2.2.2.2.1;have b4:=hx2_n (f1 u) (hf1_p u).2.2.2.2.1;refine ⟨?_,?_,?_⟩
     · change oL x' (e (ι2 (f1 v)))=oL x u;rw [(b _).1,h2.2.1,h1.2.2.2.1,← _b hv]
     · change x'.SameCycle (e (ι2 (f1 u))) (e (ι2 (f1 v)));rw [(a _ _).1,b4.2.2 (f1 v),(hf1_p u).2.2.2.2.2 v];exact hv
     · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (f1 v)));rw [(a _ _).2.2]
       by_cases b0:v=u
       · subst b0;rw [hf1_u];exact (hz2_su b1 hz1_ub).1
       · rw [hf1_ne v b0]
   · intro v hv;have b5:v≠ u:=fun h => hv (h ▸ SameCycle.refl x u)
     have aa:x v≠ u:=fun h => hv (h ▸ ⟨-1,by rw [zpow_neg_one];exact (Perm.inv_eq_iff_eq).mpr rfl⟩)
     have s:f1 v = ι1 v:=hf1_ne v b5;have a2:f1 (x v) = ι1 (x v):=hf1_ne (x v) aa;have h1:=hf1_p v;rw [s] at h1;have h2:=hx2_n (ι1 v) h1.2.2.2.2.1;refine ⟨?_,?_,fun w => ?_⟩
     · change x' (e (ι2 (ι1 v)))=e (ι2 (ι1 (x v)));rw [(a7 _).1,h2.1,h1.2.2.1,a2]
     · change oL x' (e (ι2 (ι1 v)))=oL x v;rw [(b _).1,h2.2.1,h1.2.2.2.1]
     · change x'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔x.SameCycle v w;rw [(a _ _).1,h2.2.2 (ι1 w)]
       by_cases b2:w=u
       · subst b2;constructor
         · intro ap;exact absurd ap.symm h1.2.2.2.2.1
         · intro ap;exact absurd ap.symm hv
       · rw [← hf1_ne w b2,← s];exact (hf1_p v).2.2.2.2.2 w
   · intro v hv;have h1:=a4 v hv;have h2:=hz2_su (ι1 v) h1.1;refine ⟨?_,?_⟩
     · change z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 v)));exact (a _ _).2.2.mpr h2.1
     · change oL z' (e (ι2 (ι1 v)))=_;rw [(b _).2.2,h2.2,g];omega
   · intro v hv;have h1:=q v hv;have h2:=hz2_sa (ι1 v) (hz1_xua.symm.trans h1.1);refine ⟨?_,?_⟩
     · change z'.SameCycle (e (ι2 (ι1 (x u)))) (e (ι2 (ι1 v)));exact (a _ _).2.2.mpr (f.symm.trans h2.1)
     · change oL z' (e (ι2 (ι1 v)))=_;rw [(b _).2.2,h2.2,i];omega
   · intro v b6 aq;have h1:=ae v b6 aq;have ao : ¬ z1.SameCycle a1 (ι1 v):=fun h => h1.2.1 (hz1_xua.trans h);have h2:=hz2_n (ι1 v) h1.1 ao;refine ⟨?_,?_,?_,fun w => ?_⟩
     · change ¬ z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 v)));rw [(a _ _).2.2];exact h2.1
     · change ¬ z'.SameCycle (e (ι2 (ι1 (x u)))) (e (ι2 (ι1 v)));rw [(a _ _).2.2];exact fun h => h2.2.1 (f.trans h)
     · change oL z' (e (ι2 (ι1 v)))=_;rw [(b _).2.2,h2.2.2.1,h1.2.2.1]
     · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔_;rw [(a _ _).2.2,h2.2.2.2 (ι1 w),h1.2.2.2 w]
private lemma _bb :
   ∃ x y z:Perm (Fin 4),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={2,2}∧fullCycleType y={4}∧fullCycleType z={4} ∧
     x 0=z (z 0)∧x 0≠ 0∧x (x 0)=0:=by
 let x:Perm (Fin 4):=Equiv.addRight (2:Fin 4);let y:Perm (Fin 4):=Equiv.addRight (1:Fin 4);let z:Perm (Fin 4):=Equiv.addRight (1:Fin 4)
 have l:x * y * z=1:=by
   ext i
   fin_cases i <;> decide
 have r:Transitive x y z:=by
   rw [_B l];intro i j
   have e:z ∈ Subgroup.closure ({y,z}:Set (Perm (Fin 4))) :=
     subset_closure (by simp)
   fin_cases i <;> fin_cases j
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨z,e,by decide⟩
   · exact ⟨z ^ 2,pow_mem _ e 2,by decide⟩
   · exact ⟨z ^ 3,pow_mem _ e 3,by decide⟩
   · exact ⟨z ^ 3,pow_mem _ e 3,by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨z,e,by decide⟩
   · exact ⟨z ^ 2,pow_mem _ e 2,by decide⟩
   · exact ⟨z ^ 2,pow_mem _ e 2,by decide⟩
   · exact ⟨z ^ 3,pow_mem _ e 3,by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨z,e,by decide⟩
   · exact ⟨z,e,by decide⟩
   · exact ⟨z ^ 2,pow_mem _ e 2,by decide⟩
   · exact ⟨z ^ 3,pow_mem _ e 3,by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 have m : ∀ i:Fin 4,oL x i=2:=by
   intro i
   have f : ∀ n : ℕ,((x ^ n) i).val=(i.val+2 * n) % 4:=by
     intro n
     induction n with
     | zero => simpa using (Nat.mod_eq_of_lt i.isLt).symm
     | succ n ih =>
       rw [pow_succ',Perm.mul_apply];change (((x ^ n) i).val+2) % 4=(i.val+2 * (n+1)) % 4;rw [ih];omega
   have g:(x ^ 2) i=i:=Fin.ext (by rw [f];omega)
   exact (_a1 x i 2 (by omega) g (by
     intro a b ha hb p;have hv:=congrArg Fin.val p;rw [f a,f b] at hv
     omega)).1
 have o : ∀ i:Fin 4,oL z i=4:=by
   intro i
   have f : ∀ n : ℕ,((z ^ n) i).val=(i.val+n) % 4:=by
     intro n
     induction n with
     | zero => simpa using (Nat.mod_eq_of_lt i.isLt).symm
     | succ n ih =>
       rw [pow_succ',Perm.mul_apply];change (((z ^ n) i).val+1) % 4=(i.val+(n+1)) % 4;rw [ih];omega
   have g:(z ^ 4) i=i:=Fin.ext (by rw [f];omega)
   exact (_a1 z i 4 (by omega) g (by
     intro a b ha hb p;have hv:=congrArg Fin.val p;rw [f a,f b] at hv
     omega)).1
 have s:fullCycleType x={2,2}:=by
   have h:=_N (d:=4) (k:=2) (c:=2)
     (by omega) (by omega) m
   simpa [replicate_succ] using h
 have q:fullCycleType z={4}:=by
   simpa using _N (d:=4) (k:=4) (c:=1)
     (by omega) (by omega) o
 exact ⟨x,y,z,l,r,s,q,q,by decide,by decide,by decide⟩
private lemma _ce (h : ℕ) (hh:1≤ h) :
   ∃ (x y z:Perm (Fin (4 * h))) (u₀ : Fin (4 * h)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=Multiset.replicate (2 * h) 2 ∧
     fullCycleType y={4 * h}∧fullCycleType z={4 * h} ∧
     x u₀ = z (z u₀)∧x u₀ ≠ u₀ ∧ x (x u₀)=u₀ := by
 induction h with
 | zero => omega
 | succ h' ih =>
   by_cases aj:h'=0
   · subst aj;rcases _bb with ⟨x,y,z,h1,h2,h3,h4,h5,h6,h7,h8⟩
     exact ⟨x,y,z,0,h1,h2,by simpa [replicate_succ] using h3,h4,h5,h6,h7,h8⟩
   · rcases ih (by omega) with ⟨x1,y1,z1,u1,r,aa,ab,s,j,ac,ad,ae⟩
     rcases _bb with ⟨x2,y2,z2,t,af,ag,u,v,_,_,_⟩;let p1:=z1⁻¹ u1;have b:=_b6 r t aa af p1 0;let i1:Fin (4 * h'+4):=finSumFinEquiv (Sum.inl p1);let i2:Fin (4 * h'+4):=finSumFinEquiv (Sum.inr (0:Fin 4));let x':=_e x1 x2;let y':=_e y1 y2 * swap i1 i2;let z':=swap i1 i2 * _e z1 z2
     have a4:fullCycleType x'=Multiset.replicate (2 * (h'+1)) 2:=by
       rw [_k,ab,ag,show 2 * (h'+1)=2 * h'+2 by omega,
         replicate_add]
       simp [replicate_succ]
     have ah : ¬ (_e y1 y2).SameCycle i1 i2:=_g y1 y2 p1 0;have ai : ¬ (_e z1 z2).SameCycle i1 i2:=_g z1 z2 p1 0;have l:oL y1 p1=4 * h':=_f s p1;have m:oL y2 0=4:=_f u 0;have o:oL z1 p1=4 * h':=_f j p1;have p:oL z2 0=4:=_f v 0
     have a5:fullCycleType y'={4 * (h'+1)}:=by
       have h:=_n (_e y1 y2) ah;rw [_k,s,u,_o,_G,l,m] at h;have hp:({4 * h',4}:Multiset ℕ)={4 * h'}+{4}:=rfl;rw [hp] at h
       have d:=add_right_cancel (by simpa [add_assoc,add_comm,add_left_comm] using h :
         fullCycleType y'+({4 * h'}+{4})={4 * h'+4}+({4 * h'}+{4}))
       exact d.trans (congrArg (fun n => ({n}:Multiset ℕ)) (by omega))
     have a6:fullCycleType z'={4 * (h'+1)}:=by
       have h:=_M (_e z1 z2) ai;rw [_k,j,v,_o,_G,o,p] at h;have hp:({4 * h',4}:Multiset ℕ)={4 * h'}+{4}:=rfl;rw [hp] at h
       have d:=add_right_cancel (by simpa [add_assoc,add_comm,add_left_comm] using h :
         fullCycleType z'+({4 * h'}+{4})={4 * h'+4}+({4 * h'}+{4}))
       exact d.trans (congrArg (fun n => ({n}:Multiset ℕ)) (by omega))
     obtain ⟨_,hz_inj,_⟩:=_X z1 u1;have a3:oL z1 u1=4 * h':=_f j u1
     have f:z1 u1≠ p1:=by
       intro a9
       have h2:(z1 ^ 2) u1=u1:=by
         rw [pow_two,Perm.mul_apply,a9,_p]
       have:=hz_inj 2 0 (by omega) (by omega) (by simpa using h2)
       omega
     have g:z1 (z1 u1)≠ p1:=by
       intro a9
       have h3:(z1 ^ 3) u1=u1:=by
         rw [show (3 : ℕ)=2+1 by omega,pow_succ',Perm.mul_apply,
           pow_two,Perm.mul_apply,a9,_p]
       have:=hz_inj 3 0 (by omega) (by omega) (by simpa using h3)
       omega
     let u':Fin (4 * h'+4):=finSumFinEquiv (Sum.inl u1)
     have a7:z' u'=finSumFinEquiv (Sum.inl (z1 u1)):=by
       change swap i1 i2 (_e z1 z2 u')=_;rw [_v]
       exact swap_apply_of_ne_of_ne
         (fun h => f (Sum.inl.inj (finSumFinEquiv.injective h)))
         (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h))
     have a8:z' (z' u')=finSumFinEquiv (Sum.inl (z1 (z1 u1))):=by
       rw [a7];change swap i1 i2 (_e z1 z2 (finSumFinEquiv (Sum.inl (z1 u1))))=_;rw [_v]
       exact swap_apply_of_ne_of_ne
         (fun h => g (Sum.inl.inj (finSumFinEquiv.injective h)))
         (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h))
     have i:x' u'=finSumFinEquiv (Sum.inl (x1 u1)):=_v x1 x2 u1
     have q:4 * h'+4=4 * (h'+1):=by omega
     let e:=finCongr q
     rcases _a2 q x' y' z' with
       ⟨k,w,a0,a1,a2,a,_,_⟩
     refine ⟨e.permCongr x',e.permCongr y',e.permCongr z',e u',
       k b.1,w b.2,by rw [a0,a4],by rw [a1,a5],
       by rw [a2,a6],?_,?_,?_⟩
     · rw [(a u').1,(a u').2.2,(a (z' u')).2.2,a8,i,ac]
     · rw [(a u').1];intro h
       exact ad (Sum.inl.inj (finSumFinEquiv.injective (by rw [← i];exact e.injective h)))
     · rw [(a u').1,(a (x' u')).1,i,_v,ae]
private lemma _co (h s : ℕ) (hh:1≤ h) :
   ∃ (x y z:Perm (Fin (4 * h+s))) (u₀ : Fin (4 * h+s)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=Multiset.replicate (2 * h) 2+Multiset.replicate s 1 ∧
     fullCycleType y={4 * h+s}∧fullCycleType z={4 * h+s} ∧
     x u₀ = z (z u₀)∧x u₀ ≠ u₀ ∧ x (x u₀)=u₀ := by
 induction s with
 | zero =>
   rcases _ce h hh with ⟨x,y,z,u0,h1,h2,h3,h4,h5,h6,h7,h8⟩
   exact ⟨x,y,z,u0,h1,h2,by simpa using h3,by simpa using h4,by simpa using h5,h6,h7,h8⟩
 | succ s ih =>
   rcases ih with ⟨x,y,z,u0,a0,a4,a5,a3,a1,a2,a6,a7⟩;let p:=z⁻¹ u0;have hl:=_cr a0 a4 p;let t:=swap p.succ (0:Fin (4 * h+s+1));let x':=t * _u x * t;let y':=t * _u y;let z':=_u z * t;rcases hl with ⟨hxyz',htr',hfx',hfy',hfz',_,_,_,_⟩;have m:oL y p=4 * h+s:=_f a3 p;have o:oL z p=4 * h+s:=_f a1 p;have q:oL z u0=4 * h+s:=_f a1 u0
   have f:fullCycleType x'=Multiset.replicate (2 * h) 2+Multiset.replicate (s+1) 1:=by
     rw [hfx',a5,replicate_succ,← _a]
     ac_rfl
   have g:fullCycleType y'={4 * h+(s+1)}:=by
     rw [m,a3] at hfy'
     have b:=add_right_cancel (by simpa [add_comm] using hfy' :
       fullCycleType y'+{4 * h+s}={4 * h+s+1}+{4 * h+s})
     exact b.trans (congrArg (fun n => ({n}:Multiset ℕ)) (by omega))
   have i:fullCycleType z'={4 * h+(s+1)}:=by
     rw [o,a1] at hfz'
     have b:=add_right_cancel (by simpa [add_comm] using hfz' :
       fullCycleType z'+{4 * h+s}={4 * h+s+1}+{4 * h+s})
     exact b.trans (congrArg (fun n => ({n}:Multiset ℕ)) (by omega))
   obtain ⟨_,hz_inj,_⟩:=_X z u0
   have d:u0≠ p:=by
     intro l
     have h1:(z ^ 1) u0=u0:=by
       rw [pow_one]
       conv_lhs => rw [l]
       exact _p z u0
     have:=hz_inj 1 0 (by omega) (by omega) (by simpa using h1)
     omega
   have r:z u0≠ p:=by
     intro l
     have h2:(z ^ 2) u0=u0:=by rw [pow_two,Perm.mul_apply,l,_p]
     have:=hz_inj 2 0 (by omega) (by omega) (by simpa using h2)
     omega
   have j:z (z u0)≠ p:=by
     intro l
     have h3:(z ^ 3) u0=u0:=by
       rw [show (3 : ℕ)=2+1 by omega,pow_succ',Perm.mul_apply,
         pow_two,Perm.mul_apply,l,_p]
     have:=hz_inj 3 0 (by omega) (by omega) (by simpa using h3)
     omega
   have a : ∀ v:Fin (4 * h+s),v≠ p→ t v.succ=v.succ:=fun v hv =>
     swap_apply_of_ne_of_ne (fun h => hv (Fin.succ_injective _ h)) (Fin.succ_ne_zero v)
   have e:x' u0.succ=(x u0).succ:=by
     change t (_u x (t u0.succ))=(x u0).succ
     rw [a u0 d,_K,a (x u0) (by rw [a2];exact j)]
   have k:x' (x' u0.succ)=u0.succ:=by
     rw [e];change t (_u x (t (x u0).succ))=u0.succ
     rw [a (x u0) (by rw [a2];exact j),_K,a7,a u0 d]
   have u:z' u0.succ=(z u0).succ:=by
     change _u z (t u0.succ)=(z u0).succ;rw [a u0 d,_K]
   have w:z' (z' u0.succ)=(z (z u0)).succ:=by
     rw [u];change _u z (t (z u0).succ)=(z (z u0)).succ;rw [a (z u0) r,_K]
   refine ⟨x',y',z',u0.succ,hxyz',htr',f,g,i,?_,?_,k⟩
   · rw [e,w,a2]
   · rw [e];exact fun h => a6 (Fin.succ_injective _ h)
private lemma _bV (caps:List ℕ) (f:caps.Pairwise (· ≥ ·)) :
   ∃ wmax:List ℕ,
     wmax.length=caps.length - 1 ∧
     (∀ i (hi:i < caps.length),
       (if 0 < i then wmax.getD (i - 1) 0 else 0)+wmax.getD i 0≤ caps[i]) ∧
     (∀ i (hi:i < caps.length),0 < i →
       wmax.getD (i - 1) 0+wmax.getD i 0=caps[i]):=by
 induction caps with
 | nil =>
   exact ⟨[],rfl,fun i hi => by simp at hi,fun i hi => by simp at hi⟩
 | cons a tl ih =>
   cases tl with
   | nil =>
     refine ⟨[],rfl,fun i hi => ?_,fun i hi hpos => ?_⟩
     · simp at hi;subst hi;simp
     · simp at hi;omega
   | cons b rest =>
     have hab:a≥ b:=(pairwise_cons.mp f).1 b (by simp)
     have g:(b :: rest).Pairwise (· ≥ ·):=(pairwise_cons.mp f).2
     rcases ih g with ⟨w',e,l,d⟩
     have hw'0:w'.getD 0 0≤ b:=by
       have h:=l 0 (by simp)
       simpa using h
     let w0:=b - w'.getD 0 0
     refine ⟨w0 :: w',by simp [e],?_,?_⟩
     · intro i hi
       cases i with
       | zero =>
         simp only [lt_self_iff_false,ite_false,zero_add,getD_cons_zero,
           getElem_cons_zero]
         omega
       | succ j =>
         cases j with
         | zero =>
           simp only [Nat.zero_lt_succ,ite_true,Nat.add_sub_cancel,getD_cons_zero,
             getD_cons_succ,getElem_cons_succ,getElem_cons_zero]
           omega
         | succ k =>
           have hk:k+1 < (b :: rest).length:=by simp at hi ⊢;omega
           have h:=d (k+1) hk (by omega)
           simp only [Nat.zero_lt_succ,ite_true,Nat.add_sub_cancel,getD_cons_succ,
             getElem_cons_succ]
           exact le_of_eq h
     · intro i hi hpos
       cases i with
       | zero => omega
       | succ j =>
         cases j with
         | zero =>
           simp only [Nat.add_sub_cancel,getD_cons_zero,getD_cons_succ,
             getElem_cons_succ,getElem_cons_zero]
           omega
         | succ k =>
           have hk:k+1 < (b :: rest).length:=by simp at hi ⊢;omega
           simpa [getD_cons_succ,getElem_cons_succ] using d (k+1) hk (by omega)
private lemma _c4 (l:List ℕ) (s : ℕ) (hs:s≤ l.sum) :
   ∃ l':List ℕ,l'.length=l.length∧l'.sum=s ∧ ∀ i : ℕ,l'.getD i 0≤ l.getD i 0:=by
 induction l generalizing s with
 | nil =>
   simp at hs;subst hs;exact ⟨[],rfl,rfl,fun _ => le_rfl⟩
 | cons x xs ih =>
   simp only [sum_cons] at hs;let a:=min s x
   rcases ih (s - a) (by omega) with ⟨xs',b,d,e⟩
   refine ⟨a :: xs',by simp [b],by simp [d];omega,fun i => ?_⟩
   cases i with
   | zero => simp [a]
   | succ j => simpa [getD_cons_succ] using e j
private lemma _ar (caps:List ℕ) (b:caps.Pairwise (· ≥ ·))
   (b2 : ℕ) :
   ∃ (ws:List ℕ) (t0 : ℕ),
     ws.length=caps.length - 1 ∧
     ws.sum+t0=b2 ∧
     (∀ i (hi:i < caps.length),
       (if h1:0 < i then ws.getD (i - 1) 0 else 0)+ws.getD i 0≤ caps[i]) ∧
     (t0 > 0→ ∀ i (hi:i < caps.length),0 < i →
       ws.getD (i - 1) 0+ws.getD i 0=caps[i]):=by
 rcases _bV caps b with ⟨a,d,g,j⟩
 by_cases hb:a.sum≤ b2
 · exact ⟨a,b2 - a.sum,d,by omega,g,fun _ => j⟩
 · rcases _c4 a b2 (by omega) with ⟨ws,e,h,f⟩
   refine ⟨ws,0,e.trans d,by omega,?_,fun ht0 => by omega⟩
   intro i hi;have h1:=g i hi;have h2:=f i
   split_ifs at h1 ⊢ with hpos
   · have h3:=f (i - 1);omega
   · omega
private lemma _aP {α β : Type*} [Fintype α] [DecidableEq α]
   [Fintype β] [DecidableEq β] {p:Perm α} {p':Perm β} (ι : α ↪ β) (u : α)
   (f:oL p' (ι u)=oL p u)
   (a : ∀ v : α,p.SameCycle u v→ p'.SameCycle (ι u) (ι v))
   {w : β} (hw:p'.SameCycle (ι u) w) :
   ∃ v : α,p.SameCycle u v ∧ ι v=w:=by
 classical
 have d:(_J p u).image ι ⊆ _J p' (ι u):=by
   intro y hy;rcases mem_image.mp hy with ⟨v,hv,rfl⟩;exact _y.mpr (a v (_y.mp hv))
 have b:(_J p' (ι u)).card≤ ((_J p u).image ι).card:=by
   rw [card_image_of_injective _ ι.injective];exact le_of_eq f
 have g:(_J p u).image ι = _J p' (ι u) :=
   Finset.eq_of_subset_of_card_le d b
 have e:w ∈ (_J p u).image ι := by
   rw [g];exact _y.mpr hw
 rcases mem_image.mp e with ⟨v,hv,rfl⟩;exact ⟨v,_y.mp hv,rfl⟩
private lemma _ay {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (k:a≠ b) (d:p a=b) (n:p b=a) (w : α) :
   p.SameCycle a w↔w=a∨w=b:=by
 have e:(p ^ 2) a=a:=by rw [pow_two,Perm.mul_apply,d,n]
 have h:=(_a1 p a 2 (by omega) e (by
   intro i j hi hj m
   by_cases g:i=0
   · by_cases l:j=0
     · omega
     · have o:j=1:=by omega
       subst g;subst o
       exact absurd (by simpa [d] using m) k
   · by_cases l:j=0
     · have f:i=1:=by omega
       subst f;subst l
       exact absurd (by simpa [d] using m) k.symm
     · omega)).2 w
 rw [h];constructor
 · rintro ⟨i,hi,rfl⟩
   by_cases g:i=0
   · subst g;left;rfl
   · have f:i=1:=by omega
     subst f;right;simpa using d
 · rintro (rfl | rfl)
   · exact ⟨0,by omega,rfl⟩
   · exact ⟨1,by omega,by simpa using d⟩
private lemma _cs (L:List ℕ) (b : ∀ x ∈ L,1≤ x) (u : ℕ)
   (hu:u≤ (L.map (fun x => (x - 1) / 2)).sum) :
   ∃ pairs:List (ℕ × ℕ),
     pairs.map (fun p => p.1+2 * p.2)=L ∧
     (pairs.map Prod.snd).sum=u ∧
     (∀ p ∈ pairs,1≤ p.1):=by
 induction L generalizing u with
 | nil =>
   simp at hu;subst hu
   exact ⟨[],rfl,rfl,fun _ h => by simp at h⟩
 | cons x xs ih =>
   have hx:1≤ x:=b x (by simp)
   have i : ∀ y ∈ xs,1≤ y:=fun y hy => b y (by simp [hy])
   simp only [map_cons,sum_cons] at hu;let a:=min u ((x - 1) / 2)
   rcases ih i (u - a) (by omega) with ⟨e,f,g,d⟩
   refine ⟨(x - 2 * a,a) :: e,?_,?_,?_⟩
   · simp only [map_cons,f,List.cons.injEq,and_true];omega
   · simp only [map_cons,sum_cons,g];omega
   · intro p hp;simp only [mem_cons] at hp;rcases hp with rfl | hp
     · omega
     · exact d p hp
private def _aj (a : ℕ × ℕ) (l:List (ℕ × ℕ)):List (ℕ × ℕ) :=
 match l with
 | [] => [a]
 | h :: t => if a.1≥ h.1 then a :: h :: t else h :: _aj a t
private def _ae (l:List (ℕ × ℕ)):List (ℕ × ℕ) :=
 match l with
 | [] => []
 | h :: t => _aj h (_ae t)
private lemma _bj (a : ℕ × ℕ) (l:List (ℕ × ℕ)) :
   (_aj a l).Perm (a :: l):=by
 induction l with
 | nil => simp [_aj]
 | cons h t ih =>
   dsimp only [_aj]
   split_ifs
   · exact List.Perm.refl _
   · exact (List.Perm.cons h ih).trans (List.Perm.swap a h t)
private lemma _bE (a : ℕ × ℕ) (l:List (ℕ × ℕ))
   (hl:l.Pairwise (fun p q => p.1≥ q.1)) :
   (_aj a l).Pairwise (fun p q => p.1≥ q.1):=by
 induction l with
 | nil => simp [_aj]
 | cons h t ih =>
   dsimp only [_aj]
   split_ifs with hah
   · rw [pairwise_cons];refine ⟨fun q hq => ?_,hl⟩;simp only [mem_cons] at hq;rcases hq with rfl | d
     · exact hah
     · have hhq:=(pairwise_cons.mp hl).1 q d;omega
   · rw [pairwise_cons];refine ⟨fun q hq => ?_,ih (pairwise_cons.mp hl).2⟩;have b:q ∈ a :: t:=(_bj a t).subset hq;simp only [mem_cons] at b;rcases b with rfl | d
     · omega
     · exact (pairwise_cons.mp hl).1 q d
private lemma _b7 (l:List (ℕ × ℕ)) :
   (_ae l).Perm l:=by
 induction l with
 | nil => simp [_ae]
 | cons h t ih =>
   exact (_bj h (_ae t)).trans (List.Perm.cons h ih)
private lemma _bp (l:List (ℕ × ℕ)) :
   (_ae l).Pairwise (fun p q => p.1≥ q.1):=by
 induction l with
 | nil => simp [_ae]
 | cons h t ih =>
   exact _bE h (_ae t) ih
private lemma _bz (l:List (ℕ × ℕ)) (b : ∀ p ∈ l,1≤ p.1) :
   (l.filter (fun p => decide (2≤ p.1)) ++ l.filter (fun p => decide (p.1=1))).Perm l:=by
 induction l with
 | nil => simp
 | cons a t ih =>
   have ha:1≤ a.1:=b a (by simp)
   have ht : ∀ p ∈ t,1≤ p.1:=fun p hp => b p (by simp [hp])
   by_cases h2:2≤ a.1
   · have d:a.1≠ 1:=by omega
     simp only [List.filter_cons,h2,decide_true,d,decide_false,
       Bool.false_eq_true,↓reduceIte,List.cons_append]
     exact List.Perm.cons a (ih ht)
   · have e:a.1=1:=by omega
     simp only [List.filter_cons,e];exact List.perm_middle.trans (List.Perm.cons a (ih ht))
private lemma _cl {d : ℕ} {x y z:Perm (Fin d)}
   (al:x * y * z=1) (b9:Transitive x y z) (u₀ : Fin d)
   (hL:4≤ oL z u₀) (ba:x u₀ = z (z u₀)) (bb:x u₀ ≠ u₀) (bc:x (x u₀)=u₀)
   (r : ∀ v:Fin d,z.SameCycle u₀ v→ y.SameCycle u₀ v) (us:List ℕ) :
   ∃ (x' y' z':Perm (Fin (d+2 * us.length+2 * us.sum)))
     (u₀':Fin (d+2 * us.length+2 * us.sum)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate (us.length+us.sum) 2 ∧
     fullCycleType y'+{oL y u₀} =
       fullCycleType y+{oL y u₀ + 2 * us.length+us.sum}+Multiset.replicate us.sum 1 ∧
     fullCycleType z'+{oL z u₀} =
       fullCycleType z+{oL z u₀ + us.length}+(us.map (fun u => 1+2 * u):Multiset ℕ) ∧
     oL y' u₀'=oL y u₀ + 2 * us.length+us.sum ∧
     oL z' u₀'=oL z u₀ + us.length ∧
     x' u₀'=z' (z' u₀')∧x' u₀'≠ u₀'∧x' (x' u₀')=u₀' ∧
     (∀ v:Fin (d+2 * us.length+2 * us.sum),z'.SameCycle u₀' v→ y'.SameCycle u₀' v):=by
 induction us generalizing d x y z u₀ with
 | nil =>
   refine ⟨x,y,z,u₀,al,b9,by simp,by simp,by simp,by simp;rfl,by simp;rfl,
     ba,bb,bc,r⟩
 | cons u_cnt rest ih =>

   rcases _ac al b9 u₀ 1 le_rfl (by omega)
     (by simpa using SameCycle.refl y u₀) with
     ⟨x1,y1,z1,ι1,a1,b1,hxyz1,htr1,hab1,_,_,hfx1,hfy1,hfz1,hns1,hoa1,hob1,
       hypa1,hypb1,hoya1,_,_,hzb1_arc,hx1_p,hy1_s,_,hz1_n,hcover1,_,hz1_c1⟩
   have g:z1.SameCycle b1 (ι1 u₀):=by
     have h:=hzb1_arc 0 (by omega) (by omega)
     simpa using h
   have a2:oL z1 (ι1 u₀)=oL z u₀ + 1:=by
     rw [← _b g,hob1];omega
   have a : ¬ z1.SameCycle a1 (ι1 u₀):=fun h => hns1 (h.trans g.symm);have b0:oL y1 (ι1 u₀)=oL y u₀ + 2:=(hy1_s u₀ (SameCycle.refl y u₀)).2;obtain ⟨_,hz_inj,_⟩:=_X z u₀
   have a9:z u₀ ≠ u₀ := fun h => by
     have:=hz_inj 1 0 (by omega) (by omega) (by simpa using h);omega
   have a3:z (z u₀)≠ u₀ := fun h => by
     have h2:(z ^ 2) u₀ = u₀ := by simpa [pow_two,Perm.mul_apply] using h
     have:=hz_inj 2 0 (by omega) (by omega) h2;omega
   have k:z1 (ι1 u₀) = ι1 (z u₀):=hz1_c1 rfl u₀ a9;have i:z1 (ι1 (z u₀)) = ι1 (z (z u₀)):=hz1_c1 rfl (z u₀) a3
   have aa:x1 (ι1 u₀)=z1 (z1 (ι1 u₀)):=by
     rw [k,i,(hx1_p u₀).1,ba]
   have ab:x1 (ι1 u₀)≠ ι1 u₀ := by
     rw [(hx1_p u₀).1];exact fun h => bb (ι1.injective h)
   have ac:x1 (x1 (ι1 u₀)) = ι1 u₀ := by
     rw [(hx1_p u₀).1,(hx1_p (x u₀)).1,bc]
   have a4 : ∀ w:Fin (d+2),z1.SameCycle (ι1 u₀) w→ y1.SameCycle (ι1 u₀) w:=by
     intro w hw;rcases hcover1 w with rfl | rfl | ⟨v,rfl⟩
     · exact absurd hw.symm a
     · exact hypb1
     · have bd:z.SameCycle u₀ v:=by
         by_contra hnv
         exact (hz1_n v hnv).2.1 (g.trans hw)
       exact (hy1_s v (r v bd)).1

   rcases _aY hxyz1 htr1 a1 u_cnt with
     ⟨x2,y2,z2,ι2,an,b5,b6,ao,ap,_,_,n,a0,_,_,f⟩
   let u2 := ι2 (ι1 u₀)
   have s : ¬ z1.SameCycle a1 (ι1 (z u₀)):=fun h =>
     a (h.trans (by rw [← k];exact ⟨-1,by simp⟩))
   have l:oL y2 u2=oL y u₀ + 2+u_cnt:=by
     rw [(a0 (ι1 u₀) hypa1.symm).2,hoya1]
   have m:oL z2 u2=oL z u₀ + 1:=by
     rw [(f (ι1 u₀) a).2.1,a2]
   have ad:x2 u2=z2 (z2 u2):=by
     rw [(n (ι1 u₀)).1,(f (ι1 u₀) a).2.2.2,k,
       (f (ι1 (z u₀)) s).2.2.2,i,aa,k,i]
   have ae:x2 u2≠ u2:=by
     rw [(n (ι1 u₀)).1];exact fun h => ab (ι2.injective h)
   have af:x2 (x2 u2)=u2:=by
     rw [(n (ι1 u₀)).1,(n (x1 (ι1 u₀))).1,ac]
   have a5 : ∀ w:Fin (d+2+2 * u_cnt),z2.SameCycle u2 w→ y2.SameCycle u2 w:=by
     intro w hw
     have t : ∀ v:Fin (d+2),z1.SameCycle (ι1 u₀) v→ z2.SameCycle u2 (ι2 v) :=
       fun v hv => ((f (ι1 u₀) a).2.2.1 v).mpr hv
     have ag:oL z2 (ι2 (ι1 u₀))=oL z1 (ι1 u₀):=(f (ι1 u₀) a).2.1;rcases _aP ι2 (ι1 u₀) ag t hw with ⟨v,hv,rfl⟩;have be:y1.SameCycle a1 v:=hypa1.symm.trans (a4 v hv);exact (a0 (ι1 u₀) hypa1.symm).1.symm.trans (a0 v be).1

   rcases ih an b5 u2 (by omega) ad ae af a5 with
     ⟨x3,y3,z3,u3,aq,b7,b8,ar,as,au,av,ah,ai,aj,a6⟩
   have am:(d+2+2 * u_cnt)+2 * rest.length+2 * rest.sum =
       d+2 * (u_cnt :: rest).length+2 * (u_cnt :: rest).sum:=by
     simp only [length_cons,sum_cons];omega
   let e:=finCongr am
   rcases _a2 am x3 y3 z3 with
     ⟨ak,aw,ax,ay,az,b,a7,a8⟩
   let x':=e.permCongr x3;let y':=e.permCongr y3;let z':=e.permCongr z3
   have o:fullCycleType x2=fullCycleType x+Multiset.replicate (1+u_cnt) 2:=by
     rw [b6,hfx1,add_comm 1 u_cnt,replicate_succ,← _a]
     ac_rfl
   have b2:fullCycleType x' =
       fullCycleType x+Multiset.replicate ((u_cnt :: rest).length+(u_cnt :: rest).sum) 2:=by
     rw [ax,b8,o,add_assoc,← replicate_add]
     congr 2
     simp only [length_cons,sum_cons];omega
   have p:fullCycleType y2+{oL y u₀} =
       fullCycleType y+{oL y u₀ + 2+u_cnt}+Multiset.replicate u_cnt 1:=by
     rw [hoya1] at ao
     have j:(fullCycleType y2+{oL y u₀})+{oL y u₀ + 2} =
         (fullCycleType y+{oL y u₀ + 2+u_cnt}+Multiset.replicate u_cnt 1)+{oL y u₀ + 2}:=by
       calc (fullCycleType y2+{oL y u₀})+{oL y u₀ + 2}
           = (fullCycleType y2+{oL y u₀ + 2})+{oL y u₀}:=by ac_rfl
         _=(fullCycleType y1+{oL y u₀ + 2+u_cnt}+Multiset.replicate u_cnt 1)+{oL y u₀}:=by
               rw [ao]
         _=(fullCycleType y1+{oL y u₀})+{oL y u₀ + 2+u_cnt}+Multiset.replicate u_cnt 1:=by ac_rfl
         _=(fullCycleType y+{oL y u₀ + 2})+{oL y u₀ + 2+u_cnt}+Multiset.replicate u_cnt 1:=by
               rw [hfy1]
         _=(fullCycleType y+{oL y u₀ + 2+u_cnt}+Multiset.replicate u_cnt 1)+{oL y u₀ + 2}:=by ac_rfl
     exact add_right_cancel j
   have b3:fullCycleType y'+{oL y u₀} =
       fullCycleType y+{oL y u₀ + 2 * (u_cnt :: rest).length+(u_cnt :: rest).sum} +
         Multiset.replicate (u_cnt :: rest).sum 1:=by
     rw [ay];rw [l] at ar
     have j:(fullCycleType y3+{oL y u₀})+{oL y u₀ + 2+u_cnt} =
         (fullCycleType y+{oL y u₀ + 2 * (u_cnt :: rest).length+(u_cnt :: rest).sum} +
           Multiset.replicate (u_cnt :: rest).sum 1)+{oL y u₀ + 2+u_cnt}:=by
       calc (fullCycleType y3+{oL y u₀})+{oL y u₀ + 2+u_cnt}
           = (fullCycleType y3+{oL y u₀ + 2+u_cnt})+{oL y u₀}:=by ac_rfl
         _=(fullCycleType y2+{oL y u₀ + 2+u_cnt+2 * rest.length+rest.sum} +
               Multiset.replicate rest.sum 1)+{oL y u₀}:=by rw [ar]
         _=(fullCycleType y2+{oL y u₀}) +
               {oL y u₀ + 2+u_cnt+2 * rest.length+rest.sum}+Multiset.replicate rest.sum 1:=by ac_rfl
         _=(fullCycleType y+{oL y u₀ + 2+u_cnt}+Multiset.replicate u_cnt 1) +
               {oL y u₀ + 2+u_cnt+2 * rest.length+rest.sum}+Multiset.replicate rest.sum 1:=by
               rw [p]
         _=(fullCycleType y+{oL y u₀ + 2 * (u_cnt :: rest).length+(u_cnt :: rest).sum} +
               Multiset.replicate (u_cnt :: rest).sum 1)+{oL y u₀ + 2+u_cnt}:=by
               have h1:oL y u₀ + 2+u_cnt+2 * rest.length+rest.sum =
                   oL y u₀ + 2 * (u_cnt :: rest).length+(u_cnt :: rest).sum:=by
                 simp only [length_cons,sum_cons];omega
               have h2:Multiset.replicate (u_cnt :: rest).sum 1 =
                   Multiset.replicate u_cnt 1+Multiset.replicate rest.sum 1:=by
                 rw [sum_cons,replicate_add]
               rw [h1,h2];ac_rfl
     exact add_right_cancel j
   have q:fullCycleType z2+{oL z u₀} =
       fullCycleType z+{oL z u₀ + 1}+{1+2 * u_cnt}:=by
     rw [hoa1] at ap
     rw [show oL z u₀ + 2 - 1=oL z u₀ + 1 by omega] at hfz1
     have bf:({1,oL z u₀ + 1}:Multiset ℕ)={1}+{oL z u₀ + 1}:=rfl;rw [bf] at hfz1
     have j:(fullCycleType z2+{oL z u₀})+{1} =
         (fullCycleType z+{oL z u₀ + 1}+{1+2 * u_cnt})+{1}:=by
       calc (fullCycleType z2+{oL z u₀})+{1}
           = (fullCycleType z2+{1})+{oL z u₀}:=by ac_rfl
         _=(fullCycleType z1+{1+2 * u_cnt})+{oL z u₀}:=by rw [ap]
         _=(fullCycleType z1+{oL z u₀})+{1+2 * u_cnt}:=by ac_rfl
         _=(fullCycleType z+({1}+{oL z u₀ + 1}))+{1+2 * u_cnt}:=by rw [hfz1]
         _=(fullCycleType z+{oL z u₀ + 1}+{1+2 * u_cnt})+{1}:=by ac_rfl
     exact add_right_cancel j
   have b4:fullCycleType z'+{oL z u₀} =
       fullCycleType z+{oL z u₀ + (u_cnt :: rest).length} +
         (((u_cnt :: rest).map (fun u => 1+2 * u):List ℕ):Multiset ℕ):=by
     rw [az];rw [m] at as
     have j:(fullCycleType z3+{oL z u₀})+{oL z u₀ + 1} =
         (fullCycleType z+{oL z u₀ + (u_cnt :: rest).length} +
           (((u_cnt :: rest).map (fun u => 1+2 * u):List ℕ):Multiset ℕ))+{oL z u₀ + 1}:=by
       calc (fullCycleType z3+{oL z u₀})+{oL z u₀ + 1}
           = (fullCycleType z3+{oL z u₀ + 1})+{oL z u₀}:=by ac_rfl
         _=(fullCycleType z2+{oL z u₀ + 1+rest.length} +
               (rest.map (fun u => 1+2 * u):Multiset ℕ))+{oL z u₀}:=by rw [as]
         _=(fullCycleType z2+{oL z u₀})+{oL z u₀ + 1+rest.length} +
               (rest.map (fun u => 1+2 * u):Multiset ℕ):=by ac_rfl
         _=(fullCycleType z+{oL z u₀ + 1}+{1+2 * u_cnt})+{oL z u₀ + 1+rest.length} +
               (rest.map (fun u => 1+2 * u):Multiset ℕ):=by rw [q]
         _=(fullCycleType z+{oL z u₀ + (u_cnt :: rest).length} +
               (((u_cnt :: rest).map (fun u => 1+2 * u):List ℕ):Multiset ℕ))+{oL z u₀ + 1}:=by
               have h1:oL z u₀ + 1+rest.length=oL z u₀ + (u_cnt :: rest).length:=by
                 simp only [length_cons];omega
               have h2:(((u_cnt :: rest).map (fun u => 1+2 * u):List ℕ):Multiset ℕ) =
                   (rest.map (fun u => 1+2 * u):Multiset ℕ)+{1+2 * u_cnt}:=by
                 rw [map_cons,_a0,← _a]
               rw [h1,h2];ac_rfl
     exact add_right_cancel j
   refine ⟨x',y',z',e u3,ak aq,aw b7,b2,b3,b4,?_,?_,?_,?_,?_,?_⟩
   · rw [(a7 u3).2.1,au,l];simp only [length_cons,sum_cons];omega
   · rw [(a7 u3).2.2,av,m];simp only [length_cons];omega
   · rw [(b u3).1,(b u3).2.2,(b (z3 u3)).2.2,ah]
   · rw [(b u3).1];exact fun h => ai (e.injective h)
   · rw [(b u3).1,(b (x3 u3)).1,aj]
   · intro v hv;obtain ⟨w,rfl⟩:=e.surjective v;exact (a8 u3 w).2.1.mpr (a6 w ((a8 u3 w).2.2.mp hv))
private def _E (L:List (ℕ × ℕ × ℕ)) : ℕ :=
 match L with
 | [] => 2
 | [(c0,_,_)] => c0
 | (c0,_,_) :: rest => c0+_E rest - 2
private def _D (L:List (ℕ × ℕ × ℕ)):Multiset ℕ :=
 match L with
 | [] => 0
 | [(c0,w_in,u_cnt)] => {c0+w_in+2 * u_cnt}
 | (c0,w_in,u_cnt) :: (c0',w_next,u') :: rest =>
     (c0+w_in+w_next+2 * u_cnt)::ₘ_D ((c0',w_next,u') :: rest)
private def _l (L:List (ℕ × ℕ × ℕ)) : ℕ :=
 (L.map (fun t => t.2.1)).sum
private def _i (L:List (ℕ × ℕ × ℕ)) : ℕ :=
 (L.map (fun t => t.2.2)).sum
private def _a7 (L:List (ℕ × ℕ × ℕ)) : ℕ :=
 match L with
 | [] => 0
 | (_,w_in,_) :: _ => w_in
private lemma _aW (L:List (ℕ × ℕ × ℕ)) (h : ∀ t ∈ L,2≤ t.1) :
   2≤ _E L:=by
 induction L with
 | nil => simp [_E]
 | cons hd rest ih =>
   rcases hd with ⟨c0,b,a⟩
   have e:2≤ c0:=h (c0,b,a) (by simp)
   cases rest with
   | nil => simpa [_E] using e
   | cons hd2 rest2 =>
     have d:2≤ _E (hd2 :: rest2):=ih (fun t ht => h t (by simp [ht]))
     dsimp only [_E];omega
private lemma _bZ {d : ℕ} {x y z:Perm (Fin d)}
   (c5:x * y * z=1) (cx:Transitive x y z) (tip:Fin d)
   (tail:List (ℕ × ℕ × ℕ)) (d1:tail≠ []) (cy : ∀ t ∈ tail,2≤ t.1)
   (bi:x tip≠ tip) (ag : ¬ z.SameCycle tip (x tip))
   (aa:oL z tip=_E tail)
   (p : ∀ v:Fin d,z.SameCycle tip v→ y.SameCycle tip v) :
   ∃ (x' y' z':Perm (Fin (d+2 * ((tail.length - 1)+_l tail+_i tail))))
     (ι : Fin d ↪ Fin (d+2 * ((tail.length - 1)+_l tail+_i tail))),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x +
       Multiset.replicate ((tail.length - 1)+_l tail+_i tail) 2 ∧
     fullCycleType y'+{oL y tip} =
       fullCycleType y+{oL y tip+2 * (tail.length - 1)+_i tail} +
       Multiset.replicate (_l tail) 2+Multiset.replicate (_i tail) 1 ∧
     fullCycleType z'+{_E tail,oL z (x tip)} =
       fullCycleType z+_D tail+{oL z (x tip)+_a7 tail} ∧
     oL y' (ι tip)=oL y tip+2 * (tail.length - 1)+_i tail ∧
     oL z' (ι (x tip))=oL z (x tip)+_a7 tail ∧
     (∀ v:Fin d,y.SameCycle tip v→ y'.SameCycle (ι tip) (ι v) ∧
       oL y' (ι v)=oL y tip+2 * (tail.length - 1)+_i tail) ∧
     (∀ v:Fin d,¬ x.SameCycle tip v→ x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,z.SameCycle (x tip) v→ z'.SameCycle (ι (x tip)) (ι v) ∧
       oL z' (ι v)=oL z (x tip)+_a7 tail) ∧
     (∀ v:Fin d,¬ z.SameCycle tip v→ ¬ z.SameCycle (x tip) v →
       ¬ z'.SameCycle (ι (x tip)) (ι v)∧oL z' (ι v)=oL z v ∧
       (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 induction tail generalizing d x y z tip with
 | nil => exact absurd rfl d1
 | cons hd rest ih =>
   rcases hd with ⟨c0,b,a⟩
   have co:2≤ c0:=cy (c0,b,a) (by simp)
   cases rest with
   | nil =>

     dsimp only [_E] at aa
     rcases _ag c5 cx tip bi ag b with
       ⟨x1,y1,z1,ι1,_,b6,bv,bw,bg,an,bh,a8,av,
         hy1_p,_,hx1_n,hz1_stip,hz1_spar,hz1_n⟩
     rcases _ap b6 bv (ι1 tip) a with
       ⟨x2,y2,z2,ι2,b7,bx,bz,b8,ao,hoLy2_tip,_,ce,ae,_,_,o⟩
     have ax:(d+2 * b)+2 * a =
         d+2 * (([(c0,b,a)].length - 1)+_l [(c0,b,a)] +
           _i [(c0,b,a)]):=by
       simp [_l,_i];omega
     let e:=finCongr ax
     rcases _a2 ax x2 y2 z2 with
       ⟨ap,b9,ba,bb,bc,aq,k,m⟩
     let x':=e.permCongr x2;let y':=e.permCongr y2;let z':=e.permCongr z2;let ι := (ι1.trans ι2).trans e.toEmbedding
     have bk:fullCycleType x'=fullCycleType x +
         Multiset.replicate (([(c0,b,a)].length - 1) +
           _l [(c0,b,a)]+_i [(c0,b,a)]) 2:=by
       rw [ba,bz,bw,add_assoc,← replicate_add]
       congr 2;simp [_l,_i]
     have bl:fullCycleType y'+{oL y tip} =
         fullCycleType y+{oL y tip+2 * ([(c0,b,a)].length - 1) +
           _i [(c0,b,a)]} +
         Multiset.replicate (_l [(c0,b,a)]) 2 +
         Multiset.replicate (_i [(c0,b,a)]) 1:=by
       rw [bb];rw [(hy1_p tip).1] at b8;rw [b8,bg]
       simp only [List.length_singleton,Nat.sub_self,mul_zero,add_zero,
         _l,_i,map_cons,List.map_nil,sum_cons,List.sum_nil]
       ac_rfl
     have bm:fullCycleType z'+{_E [(c0,b,a)],oL z (x tip)} =
         fullCycleType z+_D [(c0,b,a)] +
           {oL z (x tip)+_a7 [(c0,b,a)]}:=by
       rw [bc];rw [aa] at an a8;rw [a8] at ao;dsimp only [_E,_D,_a7];have cz:({c0,oL z (x tip)}:Multiset ℕ)={c0}+{oL z (x tip)}:=rfl
       have d2:({c0+b,oL z (x tip)+b}:Multiset ℕ) =
           {c0+b}+{oL z (x tip)+b}:=rfl
       rw [cz,d2] at an;rw [cz]
       have a2:(fullCycleType z2+({c0}+{oL z (x tip)}))+{c0+b} =
           (fullCycleType z+{c0+b+2 * a}+{oL z (x tip)+b})+{c0+b}:=by
         calc (fullCycleType z2+({c0}+{oL z (x tip)}))+{c0+b}
             = (fullCycleType z2+{c0+b})+({c0}+{oL z (x tip)}):=by ac_rfl
           _=(fullCycleType z1+{c0+b+2 * a})+({c0}+{oL z (x tip)}):=by rw [ao]
           _=(fullCycleType z1+({c0}+{oL z (x tip)}))+{c0+b+2 * a}:=by ac_rfl
           _=(fullCycleType z+({c0+b}+{oL z (x tip)+b}))+{c0+b+2 * a}:=by
                 rw [an]
           _=(fullCycleType z+{c0+b+2 * a}+{oL z (x tip)+b})+{c0+b}:=by ac_rfl
       exact add_right_cancel a2
     refine ⟨x',y',z',ι,ap b7,b9 bx,bk,bl,bm,?_,?_,?_,?_,?_,?_⟩
     · change oL y' (e (ι2 (ι1 tip)))=_;rw [(k _).2.1,hoLy2_tip,(hy1_p tip).1];simp [_i]
     · change oL z' (e (ι2 (ι1 (x tip))))=_;rw [(k _).2.2,(o (ι1 (x tip)) bh).2.1,av];rfl
     · intro v hv;have bn:y1.SameCycle (ι1 tip) (ι1 v):=((hy1_p tip).2 v).mpr hv;have c2:=ae (ι1 v) bn;refine ⟨?_,?_⟩
       · change y'.SameCycle (e (ι2 (ι1 tip))) (e (ι2 (ι1 v)));exact (m _ _).2.1.mpr c2.1
       · change oL y' (e (ι2 (ι1 v)))=_;rw [(k _).2.1,c2.2,(hy1_p tip).1];simp [_i]
     · intro v hv;have h1:=hx1_n v hv;have h2:=ce (ι1 v);refine ⟨?_,?_,fun w => ?_⟩
       · change x' (e (ι2 (ι1 v)))=e (ι2 (ι1 (x v)));rw [(aq _).1,h2.1,h1.1]
       · change oL x' (e (ι2 (ι1 v)))=_;rw [(k _).1,h2.2.1,h1.2.1]
       · change x'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔_;rw [(m _ _).1,h2.2.2 (ι1 w),h1.2.2 w]
     · intro v hv;have bn:=hz1_spar v hv;have bo : ¬ z1.SameCycle (ι1 tip) (ι1 v):=fun h => bh (h.trans bn.1.symm);have c2:=o (ι1 v) bo;refine ⟨?_,?_⟩
       · change z'.SameCycle (e (ι2 (ι1 (x tip)))) (e (ι2 (ι1 v)));rw [(m _ _).2.2,(o (ι1 (x tip)) bh).2.2 (ι1 v)];exact bn.1
       · change oL z' (e (ι2 (ι1 v)))=_;rw [(k _).2.2,c2.2.1,bn.2];rfl
     · intro v b4 b5;have h1:=hz1_n v b4 b5;have h2:=o (ι1 v) h1.1;refine ⟨?_,?_,fun w => ?_⟩
       · change ¬ z'.SameCycle (e (ι2 (ι1 (x tip)))) (e (ι2 (ι1 v)));rw [(m _ _).2.2,(o (ι1 (x tip)) bh).2.2 (ι1 v)];exact h1.2.1
       · change oL z' (e (ι2 (ι1 v)))=_;rw [(k _).2.2,h2.2.1,h1.2.2.1]
       · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w)))↔_;rw [(m _ _).2.2,h2.2.2 (ι1 w),h1.2.2.2 w]
   | cons hd2 rest2 =>

     let rest:=hd2 :: rest2;rcases hd2 with ⟨c0',f,u'⟩;have ay:rest≠ []:=List.cons_ne_nil _ _
     have ac : ∀ t ∈ rest,2≤ t.1:=fun t ht => cy t (by simp [rest,ht])
     have c3:2≤ _E rest:=_aW rest ac;let j:=_E rest;let g:=_E ((c0,b,a) :: rest);have c6:g=c0+j - 2:=rfl

     have i:z.SameCycle tip (z tip):=⟨1,by simp⟩
     have a6:oL z (z tip)=g:=by
       rw [← _b i,aa]
     have a5:y.SameCycle (z tip) ((z ^ (j - 1)) (z tip)):=by
       have h1:y.SameCycle tip (z tip):=p (z tip) i
       have h2:y.SameCycle tip ((z ^ (j - 1)) (z tip)) :=
         p _ (i.trans (_q rfl))
       exact h1.symm.trans h2
     rcases _ac c5 cx (z tip) j (by omega)
       (by rw [a6];omega) a5 with
       ⟨x1,y1,z1,ι1,a1,b1,b6,bv,hab1,hxa1,hxb1,bw,bg,an,hns1_ab,
         hoLz1_a,hoLz1_b,hypa1,hypb1,hoya1,_,_,hzb1_arc,hx1_p,hy1_s,_,hz1_n,
         hcover1,hne1_ab,_⟩
     rw [a6] at an hoLz1_b hzb1_arc
     have a3:oL z1 b1=c0:=by rw [hoLz1_b];omega
     have ah:(z ^ (g - 1)) (z tip)=tip:=by
       have cp:=(_X z tip).1
       have c4:2≤ g:=by omega
       have cq:g - 1+1=oL z tip:=by
         rw [aa]
         exact Nat.sub_add_cancel (by omega)
       rw [← Perm.mul_apply,← pow_succ,cq];exact cp
     have az:z1.SameCycle b1 (ι1 tip):=by
       have h:=hzb1_arc (g - 1) (by omega) (by omega)
       rwa [ah] at h
     have as:oL y (z tip)=oL y tip:=(_b (p (z tip) i)).symm;rw [as] at bg hoya1
     have ad:y1.SameCycle a1 (ι1 tip) :=
       hypa1.symm.trans (hy1_s tip (p (z tip) i).symm).1
     have au : ∀ w:Fin (d+2),z1.SameCycle a1 w→ y1.SameCycle a1 w:=by
       intro w hw;rcases hcover1 w with rfl | rfl | ⟨v,rfl⟩
       · exact SameCycle.refl _ _
       · exact absurd hw hns1_ab
       · have d3:z.SameCycle (z tip) v:=by
           by_contra hnv
           exact (hz1_n v hnv).1 hw
         have d4:y.SameCycle (z tip) v :=
           (p (z tip) i).symm.trans (p v (i.trans d3))
         exact hypa1.symm.trans (hy1_s v d4).1
     have ai : ∀ v:Fin d,¬ x1.SameCycle a1 (ι1 v):=by
       intro v d7;rcases (_ay hab1 hxa1 hxb1 (ι1 v)).mp d7 with h1 | h2
       · exact (hne1_ab v).1 h1
       · exact (hne1_ab v).2 h2

     have b0:x1 a1≠ a1:=by rw [hxa1];exact hab1.symm
     have aj : ¬ z1.SameCycle a1 (x1 a1):=by rw [hxa1];exact hns1_ab
     rcases ih b6 bv a1 ay ac b0 aj hoLz1_a au with
       ⟨x2,y2,z2,ι2,b7,bx,bz,b8,ao,cn,ar,ae,bd,
         hz2_sb,o⟩
     rw [hxa1] at ao ar hz2_sb o;have ak:_a7 rest=f:=rfl;rw [ak] at ao ar hz2_sb;have b2 : ¬ z.SameCycle (z tip) (x tip):=fun h => ag (i.trans h);have l:=hz1_n (x tip) b2;have a4:=hz2_sb (ι1 tip) az;have q:=o (ι1 (x tip)) l.1 l.2.1
     have n:x2 (ι2 (ι1 tip)) = ι2 (ι1 (x tip)):=by
       rw [(bd (ι1 tip) (ai tip)).1,(hx1_p tip).1]
     have al:x2 (ι2 (ι1 tip))≠ ι2 (ι1 tip):=by
       rw [n];exact fun h => bi (ι1.injective (ι2.injective h))
     have ab : ¬ z2.SameCycle (ι2 (ι1 tip)) (x2 (ι2 (ι1 tip))):=by
       rw [n];exact fun h => q.1 (a4.1.trans h)
     have a7:oL z2 (ι2 (ι1 tip))=c0+f:=by
       rw [a4.2,a3]
     have s:oL z2 (x2 (ι2 (ι1 tip)))=oL z (x tip):=by
       rw [n,q.2.1,l.2.2.1]

     rcases _ag b7 bx (ι2 (ι1 tip)) al ab b with
       ⟨x3,y3,z3,ι3,_,cf,cs,ct,cu,c1,r,a9,a0,
         hy3_p,_,hx3_n,_,hz3_spar,hz3_n⟩
     rw [n] at r a0 hz3_spar hz3_n;rw [a7,s] at c1;rw [a7] at a9
     have am:oL z2 (ι2 (ι1 (x tip)))=oL z (x tip):=by rwa [n] at s
     rw [am] at a0

     rcases _ap cf cs (ι3 (ι2 (ι1 tip))) a with
       ⟨x4,y4,z4,ι4,cg,cv,cw,ch,ci,aw,_,cj,ck,_,_,af⟩

     have ax:(((d+2)+2 * ((rest.length - 1)+_l rest+_i rest)) +
         2 * b)+2 * a =
         d+2 * ((((c0,b,a) :: rest).length - 1) +
           _l ((c0,b,a) :: rest) +
           _i ((c0,b,a) :: rest)):=by
       simp only [length_cons,_l,_i,map_cons,sum_cons,
         rest]
       omega
     let e:=finCongr ax
     rcases _a2 ax x4 y4 z4 with
       ⟨ap,b9,ba,bb,bc,aq,k,m⟩
     let x':=e.permCongr x4;let y':=e.permCongr y4;let z':=e.permCongr z4;let ι := (((ι1.trans ι2).trans ι3).trans ι4).trans e.toEmbedding
     have bk:fullCycleType x'=fullCycleType x +
         Multiset.replicate ((((c0,b,a) :: rest).length - 1) +
           _l ((c0,b,a) :: rest) +
           _i ((c0,b,a) :: rest)) 2:=by
       rw [ba,cw,ct,bz,bw]
       have c7:fullCycleType x+{2} +
           Multiset.replicate ((rest.length - 1)+_l rest+_i rest) 2 +
           Multiset.replicate b 2+Multiset.replicate a 2 =
           fullCycleType x +
             Multiset.replicate (1+((rest.length - 1)+_l rest +
               _i rest)+b+a) 2:=by
         conv_rhs =>
           rw [replicate_add,replicate_add,replicate_add,
             Multiset.replicate_one]
         ac_rfl
       rw [c7]
       congr 2
       simp only [length_cons,_l,_i,map_cons,sum_cons,
         rest]
       omega
     have hoLy2_tip:oL y2 (ι2 (ι1 tip)) =
         oL y tip+2+2 * (rest.length - 1)+_i rest:=by
       rw [(ae (ι1 tip) ad).2,hoya1]
     have u:oL y3 (ι3 (ι2 (ι1 tip))) =
         oL y tip+2+2 * (rest.length - 1)+_i rest:=by
       rw [(hy3_p (ι2 (ι1 tip))).1,hoLy2_tip]
     have b3:oL y tip+2+2 * (rest.length - 1)+_i rest+a =
         oL y tip+2 * (((c0,b,a) :: rest).length - 1) +
           _i ((c0,b,a) :: rest):=by
       simp only [length_cons,_i,map_cons,sum_cons,rest];omega
     have bl:fullCycleType y'+{oL y tip} =
         fullCycleType y+{oL y tip+2 * (((c0,b,a) :: rest).length - 1) +
           _i ((c0,b,a) :: rest)} +
         Multiset.replicate (_l ((c0,b,a) :: rest)) 2 +
         Multiset.replicate (_i ((c0,b,a) :: rest)) 1:=by
       rw [bb];rw [hoya1] at b8;rw [u] at ch
       have c8:fullCycleType y2+{oL y tip} =
           fullCycleType y+{oL y tip+2+2 * (rest.length - 1)+_i rest} +
           Multiset.replicate (_l rest) 2+Multiset.replicate (_i rest) 1:=by
         have a2:(fullCycleType y2+{oL y tip})+{oL y tip+2} =
             (fullCycleType y+{oL y tip+2+2 * (rest.length - 1)+_i rest} +
               Multiset.replicate (_l rest) 2 +
               Multiset.replicate (_i rest) 1)+{oL y tip+2}:=by
           calc (fullCycleType y2+{oL y tip})+{oL y tip+2}
               = (fullCycleType y2+{oL y tip+2})+{oL y tip}:=by ac_rfl
             _=(fullCycleType y1+{oL y tip+2+2 * (rest.length - 1)+_i rest} +
                   Multiset.replicate (_l rest) 2 +
                   Multiset.replicate (_i rest) 1)+{oL y tip}:=by rw [b8]
             _=(fullCycleType y1+{oL y tip}) +
                   {oL y tip+2+2 * (rest.length - 1)+_i rest} +
                   Multiset.replicate (_l rest) 2 +
                   Multiset.replicate (_i rest) 1:=by ac_rfl
             _=(fullCycleType y+{oL y tip+2}) +
                   {oL y tip+2+2 * (rest.length - 1)+_i rest} +
                   Multiset.replicate (_l rest) 2 +
                   Multiset.replicate (_i rest) 1:=by rw [bg]
             _=_:=by ac_rfl
         exact add_right_cancel a2
       have a2:(fullCycleType y4+{oL y tip}) +
             {oL y tip+2+2 * (rest.length - 1)+_i rest} =
           (fullCycleType y+{oL y tip+2 * (((c0,b,a) :: rest).length - 1) +
               _i ((c0,b,a) :: rest)} +
             Multiset.replicate (_l ((c0,b,a) :: rest)) 2 +
             Multiset.replicate (_i ((c0,b,a) :: rest)) 1) +
             {oL y tip+2+2 * (rest.length - 1)+_i rest}:=by
         calc (fullCycleType y4+{oL y tip}) +
               {oL y tip+2+2 * (rest.length - 1)+_i rest}
             = (fullCycleType y4+{oL y tip+2+2 * (rest.length - 1)+_i rest}) +
                 {oL y tip}:=by ac_rfl
           _=(fullCycleType y3+{oL y tip+2+2 * (rest.length - 1)+_i rest+a} +
                 Multiset.replicate a 1)+{oL y tip}:=by rw [ch]
           _=(fullCycleType y2+{oL y tip}) +
                 {oL y tip+2+2 * (rest.length - 1)+_i rest+a} +
                 Multiset.replicate b 2+Multiset.replicate a 1:=by rw [cu];ac_rfl
           _=(fullCycleType y+{oL y tip+2+2 * (rest.length - 1)+_i rest} +
                 Multiset.replicate (_l rest) 2 +
                 Multiset.replicate (_i rest) 1) +
                 {oL y tip+2+2 * (rest.length - 1)+_i rest+a} +
                 Multiset.replicate b 2+Multiset.replicate a 1:=by rw [c8]
           _=_:=by
                 have bp:Multiset.replicate (_l ((c0,b,a) :: rest)) 2 =
                     Multiset.replicate b 2+Multiset.replicate (_l rest) 2:=by
                   simp only [_l,map_cons,sum_cons,replicate_add]
                 have bq:Multiset.replicate (_i ((c0,b,a) :: rest)) 1 =
                     Multiset.replicate a 1+Multiset.replicate (_i rest) 1:=by
                   simp only [_i,map_cons,sum_cons,replicate_add]
                 rw [b3,bp,bq];ac_rfl
       exact add_right_cancel a2
     have bm:fullCycleType z'+{g,oL z (x tip)} =
         fullCycleType z+_D ((c0,b,a) :: rest) +
           {oL z (x tip)+b}:=by
       rw [bc]
       rw [show g+2 - j=c0 by omega] at an
       rw [a3] at ao;rw [a9] at ci
       have c9:fullCycleType z2+{g} =
           fullCycleType z+_D rest+{c0+f}:=by
         have a2:(fullCycleType z2+{g})+{j,c0} =
             (fullCycleType z+_D rest+{c0+f})+{j,c0}:=by
           calc (fullCycleType z2+{g})+{j,c0}
               = (fullCycleType z2+{j,c0})+{g}:=by ac_rfl
             _=(fullCycleType z1+_D rest+{c0+f})+{g}:=by rw [ao]
             _=(fullCycleType z1+{g})+_D rest+{c0+f}:=by ac_rfl
             _=(fullCycleType z+{j,c0})+_D rest+{c0+f}:=by rw [an]
             _=_:=by ac_rfl
         exact add_right_cancel a2
       have ca:({g,oL z (x tip)}:Multiset ℕ)={g}+{oL z (x tip)}:=rfl;have cb:({c0+f,oL z (x tip)}:Multiset ℕ)={c0+f}+{oL z (x tip)}:=rfl
       have cc:({c0+f+b,oL z (x tip)+b}:Multiset ℕ) =
           {c0+f+b}+{oL z (x tip)+b}:=rfl
       rw [cb,cc] at c1
       have cd:fullCycleType z3+({g}+{oL z (x tip)}) =
           fullCycleType z+_D rest+({c0+f+b}+{oL z (x tip)+b}):=by
         have a2:(fullCycleType z3+({g}+{oL z (x tip)}))+{c0+f} =
             (fullCycleType z+_D rest +
               ({c0+f+b}+{oL z (x tip)+b}))+{c0+f}:=by
           calc (fullCycleType z3+({g}+{oL z (x tip)}))+{c0+f}
               = (fullCycleType z3+({c0+f}+{oL z (x tip)}))+{g}:=by ac_rfl
             _=(fullCycleType z2+({c0+f+b}+{oL z (x tip)+b}))+{g}:=by
                   rw [c1]
             _=(fullCycleType z2+{g})+({c0+f+b}+{oL z (x tip)+b}):=by
                   ac_rfl
             _=(fullCycleType z+_D rest+{c0+f}) +
                   ({c0+f+b}+{oL z (x tip)+b}):=by rw [c9]
             _=_:=by ac_rfl
         exact add_right_cancel a2
       rw [ca]
       have d5:_D ((c0,b,a) :: rest) =
           _D rest+{c0+f+b+2 * a}:=by
         change (c0+b+f+2 * a)::ₘ_D rest=_
         rw [← _a,show c0+b+f+2 * a =
           c0+f+b+2 * a by omega]
       rw [d5]
       have a2:(fullCycleType z4+({g}+{oL z (x tip)}))+{c0+f+b} =
           (fullCycleType z+(_D rest+{c0+f+b+2 * a}) +
             {oL z (x tip)+b})+{c0+f+b}:=by
         calc (fullCycleType z4+({g}+{oL z (x tip)}))+{c0+f+b}
             = (fullCycleType z4+{c0+f+b})+({g}+{oL z (x tip)}):=by ac_rfl
           _=(fullCycleType z3+{c0+f+b+2 * a}) +
                 ({g}+{oL z (x tip)}):=by rw [ci]
           _=(fullCycleType z3+({g}+{oL z (x tip)})) +
                 {c0+f+b+2 * a}:=by ac_rfl
           _=(fullCycleType z+_D rest +
                 ({c0+f+b}+{oL z (x tip)+b})) +
                 {c0+f+b+2 * a}:=by rw [cd]
           _=_:=by ac_rfl
       exact add_right_cancel a2
     refine ⟨x',y',z',ι,ap cg,b9 cv,bk,bl,bm,?_,?_,?_,?_,?_,?_⟩
     · change oL y' (e (ι4 (ι3 (ι2 (ι1 tip)))))=_;rw [(k _).2.1,aw,u,b3]
     · change oL z' (e (ι4 (ι3 (ι2 (ι1 (x tip))))))=_;rw [(k _).2.2,(af _ r).2.1,a0];rfl
     · intro v hv
       have bn:y1.SameCycle a1 (ι1 v) :=
         hypa1.symm.trans (hy1_s v ((p (z tip) i).symm.trans hv)).1
       have c2:y2.SameCycle (ι2 (ι1 tip)) (ι2 (ι1 v)) :=
         (ae (ι1 tip) ad).1.symm.trans (ae (ι1 v) bn).1
       have d6:y3.SameCycle (ι3 (ι2 (ι1 tip))) (ι3 (ι2 (ι1 v))) :=
         ((hy3_p (ι2 (ι1 tip))).2 (ι2 (ι1 v))).mpr c2
       have d0:=ck (ι3 (ι2 (ι1 v))) d6;refine ⟨?_,?_⟩
       · change y'.SameCycle (e (ι4 (ι3 (ι2 (ι1 tip))))) (e (ι4 (ι3 (ι2 (ι1 v)))));exact (m _ _).2.1.mpr d0.1
       · change oL y' (e (ι4 (ι3 (ι2 (ι1 v)))))=_;rw [(k _).2.1,d0.2,u,b3]
     · intro v hv;have h2:=bd (ι1 v) (ai v)
       have cr : ¬ x2.SameCycle (ι2 (ι1 tip)) (ι2 (ι1 v)):=by
         rw [(bd (ι1 tip) (ai tip)).2.2 (ι1 v),(hx1_p tip).2.2 v];exact hv
       have h3:=hx3_n (ι2 (ι1 v)) cr;have h4:=cj (ι3 (ι2 (ι1 v)));refine ⟨?_,?_,fun w => ?_⟩
       · change x' (e (ι4 (ι3 (ι2 (ι1 v)))))=e (ι4 (ι3 (ι2 (ι1 (x v)))));rw [(aq _).1,h4.1,h3.1,h2.1,(hx1_p v).1]
       · change oL x' (e (ι4 (ι3 (ι2 (ι1 v)))))=oL x v;rw [(k _).1,h4.2.1,h3.2.1,h2.2.1,(hx1_p v).2.1]
       · change x'.SameCycle (e (ι4 (ι3 (ι2 (ι1 v))))) (e (ι4 (ι3 (ι2 (ι1 w)))))↔x.SameCycle v w;rw [(m _ _).1,h4.2.2 _,h3.2.2 _,h2.2.2 _,(hx1_p v).2.2 w]
     · intro v hv;have br : ¬ z.SameCycle (z tip) v:=fun h => ag ((i.trans h).trans hv.symm);have bs:=hz1_n v br;have cl:=o (ι1 v) bs.1 bs.2.1
       have bt:z2.SameCycle (ι2 (ι1 (x tip))) (ι2 (ι1 v)):=by
         rw [q.2.2 (ι1 v),l.2.2.2 v];exact hv
       have bj:=hz3_spar (ι2 (ι1 v)) bt
       have bu : ¬ z3.SameCycle (ι3 (ι2 (ι1 tip))) (ι3 (ι2 (ι1 v))) :=
         fun h => r (h.trans bj.1.symm)
       have cm:=af (ι3 (ι2 (ι1 v))) bu;refine ⟨?_,?_⟩
       · change z'.SameCycle (e (ι4 (ι3 (ι2 (ι1 (x tip)))))) (e (ι4 (ι3 (ι2 (ι1 v)))));rw [(m _ _).2.2,(af _ r).2.2 _];exact bj.1
       · change oL z' (e (ι4 (ι3 (ι2 (ι1 v)))))=_;rw [(k _).2.2,cm.2.1,bj.2,← n,s];rfl
     · intro v b4 b5;have br : ¬ z.SameCycle (z tip) v:=fun h => b4 (i.trans h);have bs:=hz1_n v br;have cl:=o (ι1 v) bs.1 bs.2.1
       have be : ¬ z2.SameCycle (ι2 (ι1 tip)) (ι2 (ι1 v)) :=
         fun h => cl.1 (a4.1.trans h)
       have bf : ¬ z2.SameCycle (ι2 (ι1 (x tip))) (ι2 (ι1 v)):=by
         rw [q.2.2 (ι1 v),l.2.2.2 v];exact b5
       have bj:=hz3_n (ι2 (ι1 v)) be bf;have cm:=af (ι3 (ι2 (ι1 v))) bj.1;refine ⟨?_,?_,fun w => ?_⟩
       · change ¬ z'.SameCycle (e (ι4 (ι3 (ι2 (ι1 (x tip)))))) (e (ι4 (ι3 (ι2 (ι1 v)))));rw [(m _ _).2.2,(af _ r).2.2 _];exact bj.2.1
       · change oL z' (e (ι4 (ι3 (ι2 (ι1 v)))))=oL z v;rw [(k _).2.2,cm.2.1,bj.2.2.1,cl.2.1,bs.2.2.1]
       · change z'.SameCycle (e (ι4 (ι3 (ι2 (ι1 v))))) (e (ι4 (ι3 (ι2 (ι1 w)))))↔z.SameCycle v w;rw [(m _ _).2.2,cm.2.2 _,bj.2.2.2 _,cl.2.2 _,bs.2.2.2 w]
private def _aC (rest_big:List (ℕ × ℕ)) (ws:List ℕ):List (ℕ × ℕ × ℕ) :=
 match rest_big,ws with
 | [],_ => []
 | [(c',u_cnt)],w_in :: _ => [(c' - w_in,w_in,u_cnt)]
 | (c',u_cnt) :: b2 :: bs,w_in :: w_out :: wr =>
     (c' - w_in - w_out,w_in,u_cnt) :: _aC (b2 :: bs) (w_out :: wr)
 | _,_ => []
private lemma _c2 (rest_big:List (ℕ × ℕ)) (ws:List ℕ)
   (u:rest_big≠ []) (f:ws.length=rest_big.length)
   (g : ∀ i (hi:i < rest_big.length),ws.getD i 0+ws.getD (i+1) 0+2≤ rest_big[i].1) :
   let tail:=_aC rest_big ws
   tail.length=rest_big.length ∧
   (∀ t ∈ tail,2≤ t.1) ∧
   _l tail=ws.sum ∧
   _i tail=(rest_big.map Prod.snd).sum ∧
   _a7 tail=ws.getD 0 0 ∧
   _D tail=(rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) ∧
   _E tail+2 * (rest_big.length - 1)+2 * ws.sum =
     (rest_big.map Prod.fst).sum+ws.getD 0 0 ∧
   ((∀ i (hi:i < rest_big.length),ws.getD i 0+ws.getD (i+1) 0+2=rest_big[i].1) →
     _E tail=2):=by
 induction rest_big generalizing ws with
 | nil => exact absurd rfl u
 | cons b1 bs ih =>
   rcases b1 with ⟨c1,u1⟩
   cases ws with
   | nil => simp at f
   | cons w0 wr =>
     cases bs with
     | nil =>
       cases wr with
       | cons _ _ => simp at f
       | nil =>
         have h0:=g 0 (by simp)
         simp only [getD_cons_zero,getD_cons_succ,List.getD_nil,
           getElem_cons_zero] at h0
         dsimp only [_aC]
         refine ⟨rfl,fun t ht => by simp at ht;subst ht;omega,
           by simp [_l],by simp [_i],rfl,?_,?_,?_⟩
         · dsimp only [_D];simp only [map_cons,List.map_nil,_a0]
           congr 1;omega
         · simp only [_E,List.length_singleton,Nat.sub_self,mul_zero,add_zero,
             sum_cons,List.sum_nil,map_cons,List.map_nil,getD_cons_zero]
           omega
         · intro o
           have q:=o 0 (by simp)
           simp only [getD_cons_zero,getD_cons_succ,List.getD_nil,
             getElem_cons_zero] at q
           dsimp only [_E];omega
     | cons b2 bs2 =>
       cases wr with
       | nil => simp at f
       | cons w1 wr2 =>
         have h0:=g 0 (by simp)
         simp only [Nat.zero_add,getD_cons_zero,getD_cons_succ,
           getElem_cons_zero] at h0
         have k : ∀ i (hi:i < (b2 :: bs2).length),
             (w1 :: wr2).getD i 0+(w1 :: wr2).getD (i+1) 0+2≤ (b2 :: bs2)[i].1:=by
           intro i hi
           have h:=g (i+1) (by simp at hi ⊢;omega)
           simpa [getD_cons_succ,getElem_cons_succ] using h
         have l:=ih (w1 :: wr2) (List.cons_ne_nil _ _) (by simp at f ⊢;omega) k
         dsimp only at l;rcases l with ⟨hlen',hc0',hW',hU',hhw',hms',hsum',htight'⟩;set a:=_aC (b2 :: bs2) (w1 :: wr2)
         have b:a≠ []:=by
           intro he;rw [he] at hlen';simp at hlen'
         have n:2≤ _E a:=_aW a hc0';dsimp only [_aC]
         have d:((c1 - w0 - w1,w0,u1) :: a).length=(b2 :: bs2).length+1:=by
           rw [length_cons,hlen']
         have e:_E ((c1 - w0 - w1,w0,u1) :: a) =
             (c1 - w0 - w1)+_E a - 2:=by
           cases hrt:a with
           | nil => exact absurd hrt b
           | cons _ _ => rfl
         have j:_D ((c1 - w0 - w1,w0,u1) :: a) =
             ((c1 - w0 - w1)+w0+w1+2 * u1)::ₘ_D a:=by
           cases hrt:a with
           | nil => exact absurd hrt b
           | cons hd_rt tl_rt =>
             rcases hd_rt with ⟨a_rt,s,c_rt⟩
             have m:s=w1:=by
               have h1:=hhw';rw [hrt] at h1;simpa [_a7] using h1
             subst m;rfl
         refine ⟨d,?_,?_,?_,rfl,?_,?_,?_⟩
         · intro t ht;simp only [mem_cons] at ht;rcases ht with rfl | ht
           · omega
           · exact hc0' t ht
         · rw [_l,map_cons,sum_cons,← _l,hW',sum_cons];rfl
         · rw [_i,map_cons,sum_cons,← _i,hU'];rfl
         · rw [j,hms',map_cons,_a0]
           rw [show c1 - w0 - w1+w0+w1+2 * u1=c1+2 * u1 by omega];rfl
         · rw [e];simp only [length_cons,sum_cons,map_cons,getD_cons_zero] at hsum' ⊢;omega
         · intro o
           have q:=o 0 (by simp)
           simp only [Nat.zero_add,getD_cons_zero,getD_cons_succ,
             getElem_cons_zero] at q
           have r : ∀ i (hi:i < (b2 :: bs2).length),
               (w1 :: wr2).getD i 0+(w1 :: wr2).getD (i+1) 0+2=(b2 :: bs2)[i].1:=by
             intro i hi
             have h:=o (i+1) (by simp at hi ⊢;omega)
             simpa [getD_cons_succ,getElem_cons_succ] using h
           have h2:=htight' r;rw [e,h2];omega
private lemma _bq {d : ℕ} {x y z:Perm (Fin d)}
   (a:x * y * z=1) (f:Transitive x y z)
   (u:Fin d) (g:x u≠ u) (t0 : ℕ) (b:t0 > 0→ z.SameCycle u (x u)) :
   ∃ (x' y' z':Perm (Fin (d+2 * t0))) (u':Fin (d+2 * t0)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate t0 2 ∧
     fullCycleType y'=fullCycleType y+Multiset.replicate t0 2 ∧
     fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+2 * t0} ∧
     oL y' u'=oL y u∧oL z' u'=oL z u+2 * t0:=by
 by_cases h:t0=0
 · subst h
   exact ⟨x,y,z,u,a,f,by simp,by simp,by simp,rfl,by simp⟩
 · rcases _ah a f u g (b (by omega)) t0 with
     ⟨x',y',z',ι,_,hxyz',htr',hfx',hfy',hfz',hoLz',e,_,_,_,_⟩
   exact ⟨x',y',z',ι u,hxyz',htr',hfx',hfy',hfz',(e u).1,hoLz'⟩
private lemma _c9 {d h k s W b2 u d0 : ℕ}
   {x0 y0 z0:Perm (Fin d0)} (u0:Fin d0)
   (bv:x0 * y0 * z0=1) (ci:Transitive x0 y0 z0)
   (c'0 u_0 : ℕ) (rest_big:List (ℕ × ℕ)) (ones:List (ℕ × ℕ))
   (ad:rest_big≠ [])
   (r : ∀ p ∈ (c'0,u_0) :: rest_big,2≤ p.1)
   (a6:((c'0,u_0) :: rest_big).Pairwise (fun p q => p.1≥ q.1))
   (cj:d0=4 * h+s+2 * ones.length+2 * (ones.map Prod.snd).sum)
   (bw:fullCycleType x0 =
     Multiset.replicate (2 * h+ones.length+(ones.map Prod.snd).sum) 2+Multiset.replicate s 1)
   (bx:fullCycleType y0 =
     (4 * h+s+2 * ones.length+(ones.map Prod.snd).sum) ::ₘ
       Multiset.replicate (ones.map Prod.snd).sum 1)
   (bz:fullCycleType z0 =
     (4 * h+s+ones.length)::ₘ(ones.map (fun p => 1+2 * p.2):Multiset ℕ))
   (bj:oL y0 u0=4 * h+s+2 * ones.length+(ones.map Prod.snd).sum)
   (ay:oL z0 u0=4 * h+s+ones.length)
   (c0:x0 u0=z0 (z0 u0)) (c1:x0 u0≠ u0)
   (j : ∀ v:Fin d0,z0.SameCycle u0 v→ y0.SameCycle u0 v)
   (hh:1≤ h)
   (cw:k+1=b2+u+(1+rest_big.length+ones.length)+2 * h)
   (cx:W+2=2 * (1+rest_big.length+ones.length)+u+s+4 * h)
   (cy:d+2=2 * (1+rest_big.length+ones.length)+2 * b2+2 * u+s+4 * h)
   (cf:u_0+(rest_big.map Prod.snd).sum+(ones.map Prod.snd).sum=u)
   (cg:c'0+(rest_big.map Prod.fst).sum+ones.length+2 * u=d) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=Multiset.replicate k 2+Multiset.replicate s 1 ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z =
       (((c'0,u_0) :: rest_big).map (fun p => p.1+2 * p.2):Multiset ℕ) +
       (ones.map (fun p => 1+2 * p.2):Multiset ℕ):=by
 have ch:1≤ rest_big.length:=Nat.pos_of_ne_zero (fun h0 => ad (List.eq_nil_of_length_eq_zero h0));set e:=(ones.map Prod.snd).sum;set W0:=4 * h+s+2 * ones.length+e;set L0:=4 * h+s+ones.length;set a9:=((c'0,u_0) :: rest_big).map (fun p => p.1 - 2)
 have a3:a9.Pairwise (· ≥ ·) :=
   a6.map (fun p => p.1 - 2) (fun _ _ hab => by omega)
 rcases _ar a9 a3 b2 with
   ⟨ws,t0,as,bh,an,a8⟩
 have az:ws.length=rest_big.length:=by
   simp only [a9,List.length_map,length_cons,Nat.add_sub_cancel] at as;exact as
 have a7 : ∀ i (hi:i < rest_big.length),
     ws.getD i 0+ws.getD (i+1) 0+2≤ rest_big[i].1:=by
   intro i hi
   have h:=an (i+1) (by simp only [a9,List.length_map,length_cons];omega)
   have cz:2≤ rest_big[i].1:=r rest_big[i] (mem_cons_of_mem _ (List.getElem_mem hi))
   simp only [Nat.zero_lt_succ,dif_pos,Nat.add_sub_cancel,a9,List.getElem_map,
     getElem_cons_succ] at h
   omega
 have ck:ws.getD 0 0+2≤ c'0:=by
   have h:=an 0 (by simp [a9])
   have cz:2≤ c'0:=r (c'0,u_0) (by simp)
   simp only [lt_self_iff_false,dif_neg,not_false_eq_true,zero_add,a9,List.getElem_map,
     getElem_cons_zero] at h
   omega
 have ap:=_c2 rest_big ws ad az a7;dsimp only at ap;rcases ap with ⟨f,a4,ac,a2,ba,ah,bu,t⟩;set g:=_aC rest_big ws
 have b0:g≠ []:=by intro h0;rw [h0] at f;simp at f;omega
 set a:=_E g;have aj:2≤ a:=_aW g a4
 have a0:4≤ L0:=by omega
 have bt:a+c'0=L0+2+ws.getD 0 0+2 * t0:=by omega
 have l:t0 > 0→ a=2:=by
   intro ht0;apply t;intro i hi
   have h:=a8 ht0 (i+1)
     (by simp only [a9,List.length_map,length_cons];omega) (by omega)
   have cz:2≤ rest_big[i].1:=r rest_big[i] (mem_cons_of_mem _ (List.getElem_mem hi));simp only [Nat.add_sub_cancel,a9,List.getElem_map,getElem_cons_succ] at h;omega
 have m:a≤ L0:=by
   by_cases ht0:t0=0
   · omega
   · rw [l (by omega)];omega
 have bk :
     L0+2 - a+ws.getD 0 0+2 * t0=c'0 ∧
     (2 * h+ones.length+e+1 +
       (rest_big.length - 1)+ws.sum+(rest_big.map Prod.snd).sum)+t0+u_0=k ∧
     W0+2+2 * (rest_big.length - 1)+(rest_big.map Prod.snd).sum+u_0=W ∧
     u=(e+(rest_big.map Prod.snd).sum)+u_0 ∧
     (((d0+2)+2 * ((rest_big.length - 1)+ws.sum +
       (rest_big.map Prod.snd).sum))+2 * t0)+2 * u_0=d:=by
   clear r a6 bw bx bz bj ay c0 c1 j
     a3 an a8 a7 a4 ah t l
   refine ⟨by omega,by omega,by omega,by omega,by omega⟩
 rcases bk with ⟨bb,bn,bo,bp,ao⟩

 let b:Fin d0:=if t0 > 0 then (z0 ^ 3) u0 else z0 u0
 have o:z0.SameCycle u0 b:=by
   dsimp only [b]
   split_ifs
   · exact _q rfl
   · exact ⟨1,by simp⟩
 have aq:oL z0 b=L0:=by
   rw [← _b o,ay]
 have bc:oL y0 b=W0:=by
   rw [← _b (j b o),bj]
 have ak:y0.SameCycle b ((z0 ^ (a - 1)) b):=by
   have h1:y0.SameCycle u0 b:=j b o
   have h2:y0.SameCycle u0 ((z0 ^ (a - 1)) b) :=
     j ((z0 ^ (a - 1)) b) (o.trans (_q rfl))
   exact h1.symm.trans h2
 have al:1≤ a:=Nat.le_trans (by decide:1≤ 2) aj
 have aa:a≤ oL z0 b+1:=by
   rw [aq];exact Nat.le_succ_of_le m
 rcases _ac bv ci b a al aa ak with
   ⟨x1,y1,z1,ι1,a1,b1,c9,cn,ca,bi,co,cp,bq,br,au,
     hoLz1_a,hoLz1_b,hypa1,hypb1,hoya1,_,_,hzb1_arc,hx1_p,hy1_s,_,hz1_n,
     hcover1,hne1_ab,_⟩
 rw [aq] at br hoLz1_b hzb1_arc;rw [bc] at bq hoya1;have ar:=(_X z0 u0).1;rw [ay] at ar
 have ab:0 < L0:=Nat.lt_of_lt_of_le (by decide:0 < 4) a0
 have n:L0 - 1+1=L0:=Nat.sub_add_cancel (Nat.le_trans (by decide:1≤ 4) a0)
 have a5:L0 - 3+3=L0:=Nat.sub_add_cancel (Nat.le_trans (by decide:3≤ 4) a0)
 have bd:z1.SameCycle b1 (ι1 u0):=by
   by_cases ht0:t0 > 0
   · have d1:a=2:=l ht0
     have ae:b=(z0 ^ 3) u0:=by simp [b,ht0]
     have b3:(z0 ^ (L0 - 3)) b=u0:=by
       rw [ae,← Perm.mul_apply,← pow_add,a5,ar]
     have h1:a - 1≤ L0 - 3:=by rw [d1];exact Nat.le_sub_of_add_le a0
     have h2:L0 - 3 < L0:=Nat.sub_lt ab (by decide:0 < 3)
     have h:=hzb1_arc (L0 - 3) h1 h2
     rwa [b3] at h
   · have ae:b=z0 u0:=by simp [b,ht0]
     have b3:(z0 ^ (L0 - 1)) b=u0:=by
       rw [ae,← Perm.mul_apply,← pow_succ,n,ar]
     have h:=hzb1_arc (L0 - 1) (Nat.sub_le_sub_right m 1) (Nat.sub_lt ab Nat.one_pos)
     rwa [b3] at h
 have b4:t0 > 0→ z1.SameCycle b1 (ι1 (x0 u0)):=by
   intro ht0
   have ae:b=(z0 ^ 3) u0:=by simp [b,ht0]
   have cl:L0 - 1+3=2+L0:=by
     calc L0 - 1+3=(L0 - 1+1)+2:=rfl
       _=L0+2:=by rw [n]
       _=2+L0:=Nat.add_comm L0 2
   have b3:(z0 ^ (L0 - 1)) b=x0 u0:=by
     rw [ae,← Perm.mul_apply,← pow_add,cl,pow_add,Perm.mul_apply,ar,c0];simp [pow_two,Perm.mul_apply]
   have h:=hzb1_arc (L0 - 1) (Nat.sub_le_sub_right m 1) (Nat.sub_lt ab Nat.one_pos)
   rwa [b3] at h
 have av : ∀ w:Fin (d0+2),z1.SameCycle a1 w→ y1.SameCycle a1 w:=by
   intro w hw;rcases hcover1 w with rfl | rfl | ⟨v,rfl⟩
   · exact SameCycle.refl _ _
   · exact absurd hw au
   · have d2:z0.SameCycle b v:=by
       by_contra hnv
       exact (hz1_n v hnv).1 hw
     have d3:y0.SameCycle b v :=
       (j b o).symm.trans (j v (o.trans d2))
     exact hypa1.symm.trans (hy1_s v d3).1
 have b5 : ¬ x1.SameCycle a1 (ι1 u0):=by
   intro d4;rcases (_ay ca bi co (ι1 u0)).mp d4 with h1 | h2
   · exact (hne1_ab u0).1 h1
   · exact (hne1_ab u0).2 h2

 have b6:x1 a1≠ a1:=by rw [bi];exact ca.symm
 have am : ¬ z1.SameCycle a1 (x1 a1):=by rw [bi];exact au
 rcases _bZ c9 cn a1 g b0 a4 b6 am
   hoLz1_a av with
   ⟨x2,y2,z2,ι2,hxyz2,htr2,hfx2,hfy2,hfz2,_,_,hy2_s,hx2_n,hz2_sb,_⟩
 rw [bi] at hfz2 hz2_sb;rw [hoLz1_b,ba] at hfz2 hz2_sb;rw [hoya1] at hfy2 hy2_s;rw [ah] at hfz2;set u2 := ι2 (ι1 u0);have b7:=hz2_sb (ι1 u0) bd;have af:oL z2 u2=L0+2 - a+ws.getD 0 0:=b7.2
 have b8:x2 u2 = ι2 (ι1 (x0 u0)):=by
   rw [(hx2_n (ι1 u0) b5).1,(hx1_p u0).1]
 have aw:x2 u2≠ u2:=by
   rw [b8];exact fun h => c1 (ι1.injective (ι2.injective h))
 have ag:t0 > 0→ z2.SameCycle u2 (x2 u2):=by
   intro ht0;rw [b8];exact b7.1.symm.trans (hz2_sb (ι1 (x0 u0)) (b4 ht0)).1
 have be:y1.SameCycle a1 (ι1 u0) :=
   hypa1.symm.trans (hy1_s u0 (j b o).symm).1
 have b9:oL y2 u2=W0+2+2 * (rest_big.length - 1)+(rest_big.map Prod.snd).sum:=by
   rw [(hy2_s (ι1 u0) be).2,f,a2]

 have c2:fullCycleType x2 =
     Multiset.replicate (2 * h+ones.length+e+1 +
       (rest_big.length - 1)+ws.sum+(rest_big.map Prod.snd).sum) 2 +
     Multiset.replicate s 1:=by
   rw [hfx2,cp,bw]
   have bl:2 * h+ones.length+e+1+(rest_big.length - 1)+ws.sum +
       (rest_big.map Prod.snd).sum =
       (2 * h+ones.length+e)+1 +
       ((g.length - 1)+_l g+_i g):=by
     rw [f,ac,a2];omega
   conv_rhs =>
     rw [bl,replicate_add,replicate_add,Multiset.replicate_one]
   ac_rfl
 have c3:fullCycleType y2 =
     (W0+2+2 * (rest_big.length - 1)+(rest_big.map Prod.snd).sum) ::ₘ
     (Multiset.replicate ws.sum 2 +
       Multiset.replicate (e+(rest_big.map Prod.snd).sum) 1):=by
   have c4:fullCycleType y1=(W0+2)::ₘMultiset.replicate e 1:=by
     rw [bx,← _a] at bq
     have h1:fullCycleType y1+{W0} =
         (Multiset.replicate e 1+{W0+2})+{W0}:=by
       calc fullCycleType y1+{W0}
           = Multiset.replicate e 1+{W0}+{W0+2}:=bq
         _=(Multiset.replicate e 1+{W0+2})+{W0}:=by ac_rfl
     rw [add_right_cancel h1,_a]
   rw [c4,← _a] at hfy2
   have h2:fullCycleType y2+{W0+2} =
       ((Multiset.replicate (_l g) 2 +
         (Multiset.replicate e 1+Multiset.replicate (_i g) 1)) +
         {W0+2+2 * (g.length - 1)+_i g})+{W0+2}:=by
     calc fullCycleType y2+{W0+2}
         = Multiset.replicate e 1+{W0+2} +
             {W0+2+2 * (g.length - 1)+_i g} +
             Multiset.replicate (_l g) 2 +
             Multiset.replicate (_i g) 1:=hfy2
       _=_:=by ac_rfl
   have h3:=add_right_cancel h2;rw [h3];rw [f,ac,a2,← replicate_add,_a]
 have c5:fullCycleType z2 =
     (L0+2 - a+ws.getD 0 0) ::ₘ
       ((rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) +
         (ones.map (fun p => 1+2 * p.2):Multiset ℕ)):=by
   rw [bz,← _a] at br
   have c6:fullCycleType z1 =
       (ones.map (fun p => 1+2 * p.2):Multiset ℕ)+{a,L0+2 - a}:=by
     have h1:fullCycleType z1+{L0} =
         ((ones.map (fun p => 1+2 * p.2):Multiset ℕ)+{a,L0+2 - a})+{L0}:=by
       calc fullCycleType z1+{L0}
           = (ones.map (fun p => 1+2 * p.2):Multiset ℕ)+{L0}+{a,L0+2 - a}:=br
         _=_:=by ac_rfl
     exact add_right_cancel h1
   rw [c6] at hfz2
   have h2:fullCycleType z2+{a,L0+2 - a} =
       (((rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) +
         (ones.map (fun p => 1+2 * p.2):Multiset ℕ)) +
         {L0+2 - a+ws.getD 0 0})+{a,L0+2 - a}:=by
     calc fullCycleType z2+{a,L0+2 - a}
         = (ones.map (fun p => 1+2 * p.2):Multiset ℕ)+{a,L0+2 - a} +
             (rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) +
             {L0+2 - a+ws.getD 0 0}:=hfz2
       _=_:=by ac_rfl
   rw [add_right_cancel h2,_a]

 rcases _bq hxyz2 htr2 u2 aw t0 ag with
   ⟨x3,y3,z3,u3,cb,cq,cr,cs,ai,cc,ax⟩
 have cm:fullCycleType z3=c'0 ::ₘ
     ((rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) +
       (ones.map (fun p => 1+2 * p.2):Multiset ℕ)):=by
   rw [af,c5,← _a] at ai
   have h1:fullCycleType z3+{L0+2 - a+ws.getD 0 0} =
       (((rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) +
         (ones.map (fun p => 1+2 * p.2):Multiset ℕ)) +
         {L0+2 - a+ws.getD 0 0+2 * t0}) +
         {L0+2 - a+ws.getD 0 0}:=by
     calc fullCycleType z3+{L0+2 - a+ws.getD 0 0}
         = ((rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) +
             (ones.map (fun p => 1+2 * p.2):Multiset ℕ)) +
             {L0+2 - a+ws.getD 0 0} +
             {L0+2 - a+ws.getD 0 0+2 * t0}:=ai
       _=_:=by ac_rfl
   rw [add_right_cancel h1,bb,_a]
 have c7:oL z3 u3=c'0:=by rw [ax,af,bb]

 rcases _ap cb cq u3 u_0 with
   ⟨x4,y4,z4,_,cd,ct,cu,bs,ce,_,_,_,_,_,_,_⟩
 have bf:(((d0+2)+2 * ((g.length - 1)+_l g+_i g)) +
     2 * t0)+2 * u_0=d:=by
   rw [f,ac,a2];exact ao
 have c8 : ∃ x y z:Perm (Fin ((((d0+2)+2 * ((g.length - 1)+_l g +
       _i g))+2 * t0)+2 * u_0)),
     fullCycleType x=Multiset.replicate k 2+Multiset.replicate s 1 ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z =
       (((c'0,u_0) :: rest_big).map (fun p => p.1+2 * p.2):Multiset ℕ) +
       (ones.map (fun p => 1+2 * p.2):Multiset ℕ) ∧
     x * y * z=1∧Transitive x y z:=by
   refine ⟨x4,y4,z4,?_,?_,?_,cd,ct⟩
   · rw [cu,cr,c2]
     conv_rhs => rw [← bn,replicate_add,replicate_add]
     ac_rfl
   · rw [cc,b9] at bs;rw [cs,c3,← _a] at bs
     have bg:Multiset.replicate b2 2 =
         Multiset.replicate ws.sum 2+Multiset.replicate t0 2:=by
       rw [← bh,replicate_add]
     have bm:Multiset.replicate u 1 =
         Multiset.replicate (e+(rest_big.map Prod.snd).sum) 1 +
           Multiset.replicate u_0 1:=by
       rw [bp,replicate_add]
     have h1:fullCycleType y4+{W0+2+2 * (rest_big.length - 1)+(rest_big.map Prod.snd).sum} =
         ((Multiset.replicate ws.sum 2+Multiset.replicate t0 2) +
           (Multiset.replicate (e+(rest_big.map Prod.snd).sum) 1 +
             Multiset.replicate u_0 1) +
           {W0+2+2 * (rest_big.length - 1)+(rest_big.map Prod.snd).sum+u_0}) +
         {W0+2+2 * (rest_big.length - 1)+(rest_big.map Prod.snd).sum}:=by
       calc fullCycleType y4+{W0+2+2 * (rest_big.length - 1)+(rest_big.map Prod.snd).sum}
           = (Multiset.replicate ws.sum 2 +
               Multiset.replicate (e+(rest_big.map Prod.snd).sum) 1) +
               {W0+2+2 * (rest_big.length - 1)+(rest_big.map Prod.snd).sum} +
               Multiset.replicate t0 2 +
               {W0+2+2 * (rest_big.length - 1)+(rest_big.map Prod.snd).sum+u_0} +
               Multiset.replicate u_0 1:=bs
         _=_:=by ac_rfl
     rw [add_right_cancel h1,← bg,← bm,bo,_a]
   · rw [c7,cm,← _a] at ce
     have h1:fullCycleType z4+{c'0} =
         (((rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) +
           (ones.map (fun p => 1+2 * p.2):Multiset ℕ))+{c'0+2 * u_0})+{c'0}:=by
       calc fullCycleType z4+{c'0}
           = ((rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) +
               (ones.map (fun p => 1+2 * p.2):Multiset ℕ))+{c'0}+{c'0+2 * u_0}:=ce
         _=_:=by ac_rfl
     rw [add_right_cancel h1,map_cons,_a0,← _a]
     change ((rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ) +
         (ones.map (fun p => 1+2 * p.2):Multiset ℕ))+{c'0+2 * u_0} =
       ((rest_big.map (fun p => p.1+2 * p.2):Multiset ℕ)+{c'0+2 * u_0}) +
         (ones.map (fun p => 1+2 * p.2):Multiset ℕ)
     ac_rfl
 rcases _bG bf c8 with ⟨x,y,z,d5,d6,d7,cv,d8⟩;exact ⟨x,y,z,cv,d8,d5,d6,d7⟩
private lemma _cm {d h k s W b2 u : ℕ} {c:Multiset ℕ}
   (hh:1≤ h) (hW:2≤ W) (a5 : ∀ x ∈ c,1≤ x) (b6:c≠ 0)
   (hdA:2 * k+s=d) (hdB:W+2 * b2+u=d) (cb:c.sum=d)
   (hrh:(k+s)+(1+b2+u)+c.card=d+2 - 2 * h) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=Multiset.replicate k 2+Multiset.replicate s 1 ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z=c:=by
 have r:1≤ c.card:=Nat.pos_of_ne_zero (fun h0 => b6 (Multiset.card_eq_zero.mp h0))
 have bt:2 * h≤ d:=by omega
 have al:k+1=b2+u+c.card+2 * h:=by omega
 have am:W+2=2 * c.card+u+s+4 * h:=by omega
 have an:d+2=2 * c.card+2 * b2+2 * u+s+4 * h:=by omega

 obtain ⟨L,rfl⟩:=Quotient.exists_rep c;change ∀ x ∈ L,1≤ x at a5;have au:L.sum=d:=cb;have ah:Multiset.card (L:Multiset ℕ)=L.length:=rfl;change 1≤ Multiset.card (L:Multiset ℕ) at r;change k+1=b2+u+Multiset.card (L:Multiset ℕ)+2 * h at al;change W+2=2 * Multiset.card (L:Multiset ℕ)+u+s+4 * h at am;change d+2=2 * Multiset.card (L:Multiset ℕ)+2 * b2+2 * u+s+4 * h at an;rw [ah] at r al am an
 have a2:u≤ (L.map (fun x => (x - 1) / 2)).sum:=by
   have h2 : ∀ l:List ℕ,(∀ x ∈ l,1≤ x) →
       l.sum≤ 2 * (l.map (fun x => (x - 1) / 2)).sum+2 * l.length:=by
     intro l
     induction l with
     | nil => intro _;simp
     | cons a t ih =>
       intro hl
       have ha:1≤ a:=hl a (by simp)
       have ht:=ih (fun x hx => hl x (by simp [hx]))
       simp only [sum_cons,map_cons,length_cons];omega
   have h2L:=h2 L a5;omega
 rcases _cs L a5 u a2 with ⟨w,a7,af,b3⟩
 have av:w.length=L.length:=by rw [← a7,List.length_map]
 have aw:(w.map Prod.fst).sum+2 * u=d:=by
   have ax : ∀ ps:List (ℕ × ℕ),
       (ps.map (fun p => p.1+2 * p.2)).sum=(ps.map Prod.fst).sum+2 * (ps.map Prod.snd).sum:=by
     intro ps
     induction ps with
     | nil => simp
     | cons p t ih => simp only [map_cons,sum_cons,ih];omega
   have h1:=ax w;rw [a7,au,af] at h1;omega

 let a8:=w.filter (fun p => decide (2≤ p.1));let b:=w.filter (fun p => decide (p.1=1));let ag:=_ae a8
 have m:(ag ++ b).Perm w :=
   (List.Perm.append_right b (_b7 a8)).trans (_bz w b3)
 have a3 : ∀ p ∈ ag,2≤ p.1:=by
   intro p hp;have h0:p ∈ a8:=(_b7 a8).subset hp;simpa [a8] using (List.mem_filter.mp h0).2
 have a0 : ∀ p ∈ b,p.1=1:=by
   intro p hp;simpa [b] using (List.mem_filter.mp hp).2
 have a1:ag.Pairwise (fun p q => p.1≥ q.1):=_bp a8
 have f:ag.length+b.length=L.length:=by
   rw [← List.length_append,m.length_eq,av]
 have n:(ag.map Prod.snd).sum+(b.map Prod.snd).sum=u:=by
   rw [← List.sum_append,← List.map_append,(m.map Prod.snd).sum_eq,af]
 have a9:(b.map Prod.fst).sum=b.length:=by
   have bu : ∀ l:List (ℕ × ℕ),(∀ p ∈ l,p.1=1)→ (l.map Prod.fst).sum=l.length:=by
     intro l
     induction l with
     | nil => intro _;simp
     | cons a t ih =>
       intro hl
       simp only [map_cons,sum_cons,length_cons,hl a (by simp),
         ih (fun p hp => hl p (by simp [hp]))]
       omega
   exact bu b a0
 have i:(ag.map Prod.fst).sum+b.length+2 * u=d:=by
   have h:=(m.map Prod.fst).sum_eq;rw [List.map_append,List.sum_append,a9] at h;omega
 have j:(⟦L⟧ : Multiset ℕ) =
     (ag.map (fun p => p.1+2 * p.2):Multiset ℕ) +
     (b.map (fun p => 1+2 * p.2):Multiset ℕ):=by
   have h1:((ag ++ b).map (fun p => p.1+2 * p.2)).Perm L:=by
     rw [← a7];exact m.map _
   have h2:(b.map (fun p => p.1+2 * p.2))=b.map (fun p => 1+2 * p.2):=by
     refine List.map_congr_left (fun p hp => ?_);rw [a0 p hp]
   change (L:Multiset ℕ)=_;rw [← Multiset.coe_eq_coe.mpr h1,List.map_append,h2,Multiset.coe_add]
 have a4:(b.map (fun p => 1+2 * p.2)) =
     (b.map Prod.snd).map (fun u => 1+2 * u):=by
   rw [List.map_map];rfl

 have ai:ag≠ []:=by
   intro bw;rw [bw] at f i;simp at f i;omega

 rcases _co h s hh with ⟨xb,yb,zb,ub,bd,bx,bz,be,bf,c0,c1,c2⟩;have ab:oL yb ub=4 * h+s:=_f be ub;have ao:oL zb ub=4 * h+s:=_f bf ub
 have ac : ∀ v:Fin (4 * h+s),zb.SameCycle ub v→ yb.SameCycle ub v:=by
   intro v _
   have b7:(_J yb ub).card=Fintype.card (Fin (4 * h+s)):=by
     rw [Fintype.card_fin];exact ab
   have b8:_J yb ub=Finset.univ:=Finset.eq_univ_of_card _ b7
   exact _y.mp (by rw [b8];exact mem_univ v)
 let e:=b.map Prod.snd
 rcases _cl bd bx ub (by omega) c0 c1 c2 ac e with
   ⟨x0,y0,z0,u0,as,bg,c3,bh,bi,bj,bk,bl,bm,_,ak⟩
 have g:e.length=b.length:=List.length_map _;have o:e.sum=(b.map Prod.snd).sum:=rfl
 have ap:fullCycleType x0 =
     Multiset.replicate (2 * h+b.length+(b.map Prod.snd).sum) 2 +
       Multiset.replicate s 1:=by
   rw [c3,bz,g,o]
   have b9:Multiset.replicate (2 * h) 2+Multiset.replicate s 1 +
       Multiset.replicate (b.length+(b.map Prod.snd).sum) 2 =
       (Multiset.replicate (2 * h) 2 +
         Multiset.replicate (b.length+(b.map Prod.snd).sum) 2) +
         Multiset.replicate s 1:=by ac_rfl
   rw [b9,← replicate_add]
   congr 2;omega
 have aq:fullCycleType y0 =
     (4 * h+s+2 * b.length+(b.map Prod.snd).sum) ::ₘ
       Multiset.replicate (b.map Prod.snd).sum 1:=by
   rw [ab,be] at bh
   have h1:fullCycleType y0+{4 * h+s} =
       ({4 * h+s+2 * e.length+e.sum}+Multiset.replicate e.sum 1) +
         {4 * h+s}:=by
     calc fullCycleType y0+{4 * h+s}
         = {4 * h+s}+{4 * h+s+2 * e.length+e.sum} +
             Multiset.replicate e.sum 1:=bh
       _=_:=by ac_rfl
   have h2:=add_right_cancel h1;rw [h2,g,o,add_comm,_a]
 have ar:fullCycleType z0 =
     (4 * h+s+b.length)::ₘ(b.map (fun p => 1+2 * p.2):Multiset ℕ):=by
   rw [ao,bf] at bi
   have h1:fullCycleType z0+{4 * h+s} =
       ({4 * h+s+e.length}+(e.map (fun u => 1+2 * u):Multiset ℕ)) +
         {4 * h+s}:=by
     calc fullCycleType z0+{4 * h+s}
         = {4 * h+s}+{4 * h+s+e.length} +
             (e.map (fun u => 1+2 * u):Multiset ℕ):=bi
       _=_:=by ac_rfl
   have h2:=add_right_cancel h1;rw [h2,g,← a4,add_comm,_a]
 have ad:oL y0 u0=4 * h+s+2 * b.length+(b.map Prod.snd).sum:=by
   rw [bj,ab,g,o]
 have a6:oL z0 u0=4 * h+s+b.length:=by
   rw [bk,ao,g]

 cases hbig_eq:ag with
 | nil => exact absurd hbig_eq ai
 | cons b0 rest_big =>
   rcases b0 with ⟨ca,aa⟩;rw [hbig_eq] at f n i j a3 a1
   cases rest_big with
   | nil =>

     have ae:z0.SameCycle u0 (x0 u0):=by
       rw [bl];exact ⟨2,by simp [pow_two,Perm.mul_apply]⟩
     rcases _ah as bg u0 bm ae b2 with
       ⟨x1,y1,z1,ι1,_,bn,c4,c5,c6,bo,bp,bq,_,_,_,_⟩
     rcases _ap bn c4 (ι1 u0) aa with
       ⟨x2,y2,z2,_,br,c7,c8,b4,b5,_,_,_,_,_,_,_⟩
     simp only [List.length_singleton,map_cons,List.map_nil,sum_cons,List.sum_nil,
       add_zero] at f n i
     have aj:((4 * h+s+2 * e.length+2 * e.sum)+2 * b2)+2 * aa=d:=by
       rw [g,o];omega
     have ba : ∃ x y z:Perm (Fin (((4 * h+s+2 * e.length+2 * e.sum) +
           2 * b2)+2 * aa)),
         fullCycleType x=Multiset.replicate k 2+Multiset.replicate s 1 ∧
         fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
         fullCycleType z = ⟦L⟧ ∧
         x * y * z=1∧Transitive x y z:=by
       refine ⟨x2,y2,z2,?_,?_,?_,br,c7⟩
       · rw [c8,c5,ap]
         have ay:(2 * h+b.length+(b.map Prod.snd).sum)+b2+aa=k:=by omega
         conv_rhs => rw [← ay,replicate_add,replicate_add]
         ac_rfl
       · rw [(bq u0).1,ad] at b4;rw [c6,aq,← _a] at b4
         have cc:4 * h+s+2 * b.length+(b.map Prod.snd).sum+aa=W:=by omega
         have cd:Multiset.replicate u 1 =
             Multiset.replicate (b.map Prod.snd).sum 1+Multiset.replicate aa 1:=by
           rw [show u=(b.map Prod.snd).sum+aa by omega,replicate_add]
         have bv:fullCycleType y2+{4 * h+s+2 * b.length+(b.map Prod.snd).sum} =
             (W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1)) +
               {4 * h+s+2 * b.length+(b.map Prod.snd).sum}:=by
           rw [b4,cc,cd,← _a];ac_rfl
         exact add_right_cancel bv
       · rw [bp,a6] at b5;rw [a6,ar,← _a] at bo
         have bb:fullCycleType z1 =
             (b.map (fun p => 1+2 * p.2):Multiset ℕ)+{4 * h+s+b.length+2 * b2}:=by
           have h1:fullCycleType z1+{4 * h+s+b.length} =
               ((b.map (fun p => 1+2 * p.2):Multiset ℕ) +
                 {4 * h+s+b.length+2 * b2})+{4 * h+s+b.length}:=by
             calc fullCycleType z1+{4 * h+s+b.length}
                 = (b.map (fun p => 1+2 * p.2):Multiset ℕ)+{4 * h+s+b.length} +
                     {4 * h+s+b.length+2 * b2}:=bo
               _=_:=by ac_rfl
           exact add_right_cancel h1
         rw [bb] at b5
         have bc:fullCycleType z2 =
             (b.map (fun p => 1+2 * p.2):Multiset ℕ) +
               {4 * h+s+b.length+2 * b2+2 * aa}:=by
           have h1:fullCycleType z2+{4 * h+s+b.length+2 * b2} =
               ((b.map (fun p => 1+2 * p.2):Multiset ℕ) +
                 {4 * h+s+b.length+2 * b2+2 * aa}) +
                 {4 * h+s+b.length+2 * b2}:=by
             calc fullCycleType z2+{4 * h+s+b.length+2 * b2}
                 = (b.map (fun p => 1+2 * p.2):Multiset ℕ) +
                     {4 * h+s+b.length+2 * b2} +
                     {4 * h+s+b.length+2 * b2+2 * aa}:=b5
               _=_:=by ac_rfl
           exact add_right_cancel h1
         rw [bc,j]
         simp only [map_cons,List.map_nil,_a0,Multiset.coe_nil,
           ← _a,zero_add]
         have az:4 * h+s+b.length+2 * b2+2 * aa=ca+2 * aa:=by omega
         rw [az,add_comm]
     rcases _bG aj ba with ⟨x,y,z,ce,cf,cg,c9,ch⟩;exact ⟨x,y,z,c9,ch,ce,cf,cg⟩
   | cons b1 bs =>

     rw [j];simp only [length_cons,map_cons,sum_cons] at f n i
     exact _c9 u0 as bg ca aa (b1 :: bs) b (List.cons_ne_nil _ _)
       a3 a1 (by rw [g,o]) ap aq ar ad a6
       bl bm ak hh
       (by simp only [length_cons];omega)
       (by simp only [length_cons];omega)
       (by simp only [length_cons];omega)
       (by simp only [map_cons,sum_cons];omega)
       (by simp only [map_cons,sum_cons];omega)
private lemma _ca {d h f k s b2 u : ℕ} {c:Multiset ℕ}
   (hh:1≤ h) (hf:2≤ f) (a : ∀ x ∈ c,1≤ x) (e:c≠ 0)
   (o:f+2 * k+s=d) (p:2 * b2+u=d) (q:c.sum=d)
   (hrh:(1+k+s)+(b2+u)+c.card=d+2 - 2 * h) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
     fullCycleType y=Multiset.replicate b2 2+Multiset.replicate u 1 ∧
     fullCycleType z=c:=by
 have h1:=_cm hh hf a e p o q (by omega)
 have g : ∃ x y z:Perm (Fin d),
     fullCycleType x=Multiset.replicate b2 2+Multiset.replicate u 1 ∧
     fullCycleType y=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
     fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
   rcases h1 with ⟨x,y,z,b,j,l,m,n⟩;exact ⟨x,y,z,l,m,n,b,j⟩
 have i:=_at (_aL (_at (_at g)));rcases i with ⟨x,y,z,l,m,n,b,j⟩;exact ⟨x,y,z,b,j,l,m,n⟩
private lemma _A {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   (p ^ oL p u) u=u ∧
   (∀ k : ℕ,(p ^ k) u=u→ oL p u ∣ k) ∧
   (∀ i j : ℕ,i < oL p u→ j < oL p u→ (p ^ i) u=(p ^ j) u→ i=j) ∧
   _J p u=(Finset.range (oL p u)).image (fun i => (p ^ i) u):=by
 classical
 have t : ∃ n : ℕ,0 < n∧(p ^ n) u=u:=by
   have w : ¬ Function.Injective (fun i:Fin (d+1) => (p ^ i.val) u):=by
     intro hinj;have g:=card_image_of_injective Finset.univ hinj
     have a0:(Finset.univ.image (fun i:Fin (d+1) => (p ^ i.val) u)).card ≤
         (Finset.univ:Finset (Fin d)).card:=Finset.card_le_card (Finset.subset_univ _)
     simp at g a0;omega
   rw [Function.Injective] at w;push Not at w;rcases w with ⟨i,j,heq,a1⟩;have x:i.val≠ j.val:=fun h => a1 (Fin.ext h);rcases lt_or_gt_of_ne x with hlt | a2
   · refine ⟨j.val - i.val,by omega,(p ^ i.val).injective ?_⟩
     rw [← Perm.mul_apply,← pow_add,show i.val+(j.val - i.val)=j.val by omega]
     exact heq.symm
   · refine ⟨i.val - j.val,by omega,(p ^ j.val).injective ?_⟩
     rw [← Perm.mul_apply,← pow_add,show j.val+(i.val - j.val)=i.val by omega]
     exact heq
 let e:=Nat.find t;have f:0 < e∧(p ^ e) u=u:=Nat.find_spec t;have o : ∀ k < e,¬ (0 < k∧(p ^ k) u=u):=fun k hk => Nat.find_min t hk
 have l : ∀ q : ℕ,(p ^ (e * q)) u=u:=by
   intro q;induction q with
   | zero => rfl
   | succ q ih =>
     rw [Nat.mul_succ,Nat.add_comm,pow_add,Perm.mul_apply,ih,f.2]
 have m : ∀ n : ℕ,(p ^ n) u=(p ^ (n % e)) u:=by
   intro n
   conv_lhs => rw [← Nat.mod_add_div n e,pow_add,Perm.mul_apply,l]
 have hinj : ∀ i j : ℕ,i < e→ j < e→ (p ^ i) u=(p ^ j) u→ i=j:=by
   intro i j hi hj heq
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt | a2
   · have h1:(p ^ (j - i)) u=u:=(p ^ i).injective (by
       rw [← Perm.mul_apply,← pow_add,show i+(j - i)=j by omega];exact heq.symm)
     exact o (j - i) (by omega) ⟨by omega,h1⟩
   · have h1:(p ^ (i - j)) u=u:=(p ^ j).injective (by
       rw [← Perm.mul_apply,← pow_add,show j+(i - j)=i by omega];exact heq)
     exact o (i - j) (by omega) ⟨by omega,h1⟩
 have r : ∀ z : ℤ,∃ i < e,(p ^ z) u=(p ^ i) u:=by
   intro z;induction z using Int.induction_on with
   | zero => exact ⟨0,f.1,rfl⟩
   | succ z ih =>
     rcases ih with ⟨i,hi,heq⟩
     rw [show (z : ℤ)+1=1+(z : ℤ) by omega,zpow_add,zpow_one,Perm.mul_apply,heq]
     by_cases hlt:i+1 < e
     · exact ⟨i+1,hlt,by rw [pow_succ',Perm.mul_apply]⟩
     · refine ⟨0,f.1,?_⟩
       have h1:i+1=e:=by omega
       rw [← Perm.mul_apply,← pow_succ',h1,f.2];rfl
   | pred z ih =>
     rcases ih with ⟨i,hi,heq⟩
     rw [show -(z : ℤ) - 1=(-1 : ℤ) + -(z : ℤ) by omega,zpow_add,zpow_neg_one,Perm.mul_apply,heq]
     cases i with
     | zero =>
       refine ⟨e - 1,by omega,p.injective ?_⟩
       rw [_p,← Perm.mul_apply,← pow_succ',show e - 1+1=e by omega,f.2];rfl
     | succ i' =>
       refine ⟨i',by omega,p.injective ?_⟩
       rw [_p,← Perm.mul_apply,← pow_succ']
 have s:_J p u=(Finset.range e).image (fun i => (p ^ i) u):=by
   refine Finset.ext fun v => ?_;simp only [_y,mem_image,mem_range];constructor
   · rintro ⟨z,rfl⟩;rcases r z with ⟨i,hi,heq⟩;exact ⟨i,hi,heq.symm⟩
   · rintro ⟨i,_,rfl⟩;exact ⟨(i : ℤ),by simp⟩
 have g:oL p u=e:=by
   rw [oL,s,Finset.card_image_of_injOn (fun a ha b hb hab =>
     hinj a b (mem_range.mp ha) (mem_range.mp hb) hab),Finset.card_range]
 rw [g];refine ⟨f.2,fun k hk => ?_,hinj,s⟩;rw [m] at hk
 by_contra hnd
 have y:0 < k % e:=Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0);exact o (k % e) (Nat.mod_lt k f.1) ⟨y,hk⟩
private lemma _ab {d : ℕ} (p:Perm (Fin d)) :
   (fullCycleType p).count 0=0:=by
 refine count_eq_zero.mpr (fun hmem => ?_);rcases _aJ hmem with ⟨u,hu⟩;have:=_aF p u;omega
private lemma _I {d : ℕ} {p:Perm (Fin d)}
   (u:Fin d) (hu:oL p u=d):fullCycleType p={d}:=by
 classical
 have e:0 < d:=by have:=_aF p u;omega
 have g:_J p u=Finset.univ :=
   Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];exact hu)
 have b : ∀ v:Fin d,p.SameCycle u v:=fun v => by
   rw [← _y,g];exact mem_univ v
 have a : ∀ v:Fin d,oL p v=d:=fun v => by
   rw [← _b (b v),hu]
 ext m
 by_cases i:m=0
 · subst i;rw [_ab,count_singleton,
     if_neg (Nat.ne_of_gt e).symm]
 · have f:0 < m:=Nat.pos_of_ne_zero i;apply Nat.eq_of_mul_eq_mul_left f;rw [_Q]
   by_cases h:m=d
   · subst h
     have hf:Finset.univ.filter (fun v:Fin m => oL p v=m)=Finset.univ:=by
       ext v;simp [a v]
     rw [hf,card_univ,Fintype.card_fin];simp
   · have hf:Finset.univ.filter (fun v:Fin d => oL p v=m) = ∅ := by
       ext v;simp [a v,Ne.symm h]
     rw [hf,Finset.card_empty,count_singleton,if_neg h,mul_zero]
private lemma _a5 {n : ℕ} (f:Fin n→ ℕ) (i:Fin n) (v : ℕ) :
   Finset.univ.val.map (Function.update f i v)+{f i} =
     Finset.univ.val.map f+{v}:=by
 classical
 have b:(Finset.univ:Finset (Fin n))=insert i (Finset.univ.erase i) :=
   (Finset.insert_erase (mem_univ i)).symm
 have d:i ∉ Finset.univ.erase i:=Finset.notMem_erase i _
 have hv:(Finset.univ:Finset (Fin n)).val=i::ₘ(Finset.univ.erase i).val:=by
   conv_lhs => rw [b]
   exact Finset.insert_val_of_notMem d
 have a:(Finset.univ.erase i).val.map (Function.update f i v) =
     (Finset.univ.erase i).val.map f:=by
   refine Multiset.map_congr rfl fun j hj => ?_;have e:j ∈ Finset.univ.erase i:=hj;have g:j≠ i:=(Finset.mem_erase.mp e).1;exact Function.update_of_ne g v f
 rw [hv,Multiset.map_cons,Multiset.map_cons,Function.update_self,a,
   _ba]
private lemma _z {d1 d2 : ℕ} (h:d1=d2)
   {x y z:Perm (Fin d1)} (a:x * y * z=1) (b:Transitive x y z) :
   let e:=finCongr h;let x':=e.permCongr x;let y':=e.permCongr y;let z':=e.permCongr z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x ∧
   fullCycleType y'=fullCycleType y ∧
   fullCycleType z'=fullCycleType z ∧
   (∀ v:Fin d1,x' (e v)=e (x v)∧y' (e v)=e (y v)∧z' (e v)=e (z v)) ∧
   (∀ v w:Fin d1,(x'.SameCycle (e v) (e w)↔x.SameCycle v w) ∧
     (y'.SameCycle (e v) (e w)↔y.SameCycle v w) ∧
     (z'.SameCycle (e v) (e w)↔z.SameCycle v w)) ∧
   (∀ v:Fin d1,oL x' (e v)=oL x v∧oL y' (e v)=oL y v∧oL z' (e v)=oL z v):=by
 subst h
 have hr : ∀ p:Perm (Fin d1),(finCongr (rfl:d1=d1)).permCongr p=p:=fun p => by
   ext v;simp
 dsimp only;rw [hr,hr,hr]
 exact ⟨a,b,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩,
   fun _ _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩
private lemma _b8 {d1 d2 : ℕ}
   {x1 y1 z1:Perm (Fin d1)} {x2 y2 z2:Perm (Fin d2)}
   (i:x1 * y1 * z1=1) (j:x2 * y2 * z2=1)
   (m:Transitive x1 y1 z1) (n:Transitive x2 y2 z2)
   (u1:Fin d1) (u2:Fin d2) :
   let i1:=finSumFinEquiv (Sum.inl u1);let i2:=finSumFinEquiv (Sum.inr u2);let j1:=finSumFinEquiv (Sum.inl (z1 u1));let j2:=finSumFinEquiv (Sum.inr (z2 u2));let x':=_e x1 x2;let y':=_e y1 y2 * swap j1 j2;let z':=_e z1 z2 * swap i1 i2
   x' * y' * z'=1∧Transitive x' y' z':=by
 intro i1 i2 j1 j2 x' y' z'
 have f : ∀ {d : ℕ} {a b c:Perm (Fin d)},a * b * c=1→ b * c * a=1:=by
   intro d a b c g
   have h1:b * c=a⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using g)
   rw [h1,inv_mul_cancel]
 have e : ∀ {d : ℕ} {a b c:Perm (Fin d)} (g:a * b * c=1),
     Transitive a b c→ Transitive b c a:=by
   intro d a b c g q;rw [_Z (f g)];exact (_B g).mp q
 have h1:=f i;have h2:=f j;have o:=e i m;have p:=e j n;have k:=_br h1 h2 u1 u2;have h:=_bs h1 h2 o p u1 u2;have l:x' * y' * z'=1:=f (f k);exact ⟨l,e (f k) (e k h)⟩
private lemma _av {d : ℕ} {x y z:Perm (Fin d)}
   (an:x * y * z=1) (bz:Transitive x y z)
   (p:Fin d) (c1 : ℕ) (hc1:1≤ c1) (hc2:c1≤ oL z (x p)) :
   let q:=x p;let L:=oL z q;let u:=(z ^ (L+1 - c1)) q;let x':=_u x * swap p.succ (0:Fin (d+1));let y':=_u y * swap u.succ (0:Fin (d+1));let z':=swap u.succ (0:Fin (d+1)) * swap (z q).succ (0:Fin (d+1)) * _u z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   x' 0=q.succ∧x' p.succ=0∧(∀ v:Fin d,v≠ p→ x' v.succ=(x v).succ) ∧
   fullCycleType x'+{oL x p}=fullCycleType x+{oL x p+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{L}=fullCycleType z+{c1,L+1 - c1} ∧
   oL x' 0=oL x p+1∧x'.SameCycle p.succ 0 ∧
   (∀ v:Fin d,x.SameCycle p v→ x'.SameCycle 0 v.succ∧oL x' v.succ=oL x p+1) ∧
   (∀ v:Fin d,¬ x.SameCycle p v→ ¬ x'.SameCycle 0 v.succ∧oL x' v.succ=oL x v ∧
     (∀ w:Fin d,x'.SameCycle v.succ w.succ↔x.SameCycle v w)) ∧
   oL y' 0=oL y u+1∧y'.SameCycle u.succ 0 ∧
   (∀ v:Fin d,y.SameCycle u v→ y'.SameCycle 0 v.succ∧oL y' v.succ=oL y u+1) ∧
   (∀ v:Fin d,¬ y.SameCycle u v→ ¬ y'.SameCycle 0 v.succ∧oL y' v.succ=oL y v) ∧
   ¬ z'.SameCycle 0 q.succ∧oL z' 0=L+1 - c1∧oL z' q.succ=c1 ∧
   (c1=L→ z'=_u z) ∧
   (∀ j : ℕ,j < c1→ z'.SameCycle q.succ ((z ^ (L - j)) q).succ) ∧
   (∀ i : ℕ,1≤ i→ i < L+1 - c1→ z'.SameCycle 0 ((z ^ i) q).succ) ∧
   (∀ v:Fin d,¬ z.SameCycle q v →
     oL z' v.succ=oL z v ∧ ¬ z'.SameCycle 0 v.succ ∧ ¬ z'.SameCycle q.succ v.succ ∧
     (∀ w:Fin d,z'.SameCycle v.succ w.succ↔z.SameCycle v w)∧z' v.succ=(z v).succ):=by
 intro q L u x' y' z'
 have ao:y (z q)=p:=by
   have h1:y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using an)
   have h2:(y * z) q=x⁻¹ q:=by rw [h1]
   simpa [q,Perm.mul_apply,_P] using h2
 have b0:swap p.succ (0:Fin (d+1)) * _u y=_u y * swap (z q).succ (0:Fin (d+1)):=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [_a4,_K,ao]
   · by_cases hi:i=z q
     · subst hi;simp [_a4,_K,ao]
     · have bg:i.succ≠ (z q).succ:=fun h => hi (Fin.succ_injective _ h)
       have bh:(y i).succ≠ p.succ:=fun h => hi (y.injective (by
         rw [ao];exact Fin.succ_injective _ h))
       simp [_K,swap_apply_of_ne_of_ne bg (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne bh (Fin.succ_ne_zero (y i))]
 have b1:x' * y' * z'=1:=by
   calc x' * y' * z'
       = _u x * (swap p.succ 0 * _u y) * (swap u.succ 0 * swap u.succ 0) *
           swap (z q).succ 0 * _u z:=by simp only [x',y',z',mul_assoc]
     _=_u x * (_u y * swap (z q).succ 0) * swap (z q).succ 0 * _u z:=by
           rw [b0,swap_mul_self,mul_one]
     _=_u x * _u y * (swap (z q).succ 0 * swap (z q).succ 0) * _u z:=by group
     _=_u (x * y * z):=by rw [swap_mul_self,mul_one,← _bd,← _bd]
     _=1:=by rw [an,_c3]
 have bi:Transitive x' y' z':=by
   rw [_Z b1];have ap:=(_Z an).mp bz;let G:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d+1))))
   have a3:x' ∈ G:=subset_closure (by simp)
   have a8:y' ∈ G:=subset_closure (by simp)
   have c0:x' 0=q.succ:=by simp [x',_K,q]
   have al : ∀ a:Fin d,
       (∃ g ∈ G,g a.succ=(x a).succ)∧(∃ g ∈ G,g a.succ=(y a).succ):=by
     intro a;constructor
     · by_cases bw:a=p
       · subst bw
         exact ⟨x' * x',G.mul_mem a3 a3,by simp [x',_a4,_K]⟩
       · have b2:a.succ≠ p.succ:=fun h => bw (Fin.succ_injective _ h)
         exact ⟨x',a3,by simp [x',swap_apply_of_ne_of_ne b2 (Fin.succ_ne_zero a),_K]⟩
     · by_cases bx:a=u
       · subst bx
         exact ⟨y' * y',G.mul_mem a8 a8,by simp [y',_a4,_K]⟩
       · have b2:a.succ≠ u.succ:=fun h => bx (Fin.succ_injective _ h)
         exact ⟨y',a8,by simp [y',swap_apply_of_ne_of_ne b2 (Fin.succ_ne_zero a),_K]⟩
   have b3 : ∀ g0 ∈ Subgroup.closure ({x,y}:Set (Perm (Fin d))),
       ∀ a:Fin d,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 bp
     induction bp using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (al a).1
       · exact (al a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,cd,h2⟩;rcases ih1 (f2 a) with ⟨g1,ce,h1⟩
       exact ⟨g1 * g2,G.mul_mem ce cd,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_P g]
   have a4 : ∀ i:Fin d,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases ap q i with ⟨g0,bp,bu⟩;rcases b3 g0 bp q with ⟨g,hg,cf⟩
     exact ⟨g * x',G.mul_mem hg a3,by simp [c0,cf,bu]⟩
   intro i j
   have c2 : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ a4 i
   have c3 : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ a4 j
   rcases c2 with ⟨gi,bu,hi⟩;rcases c3 with ⟨gj,cg,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem cg (G.inv_mem bu),by simp [← hi,hj]⟩
 have bj:x' 0=q.succ:=by simp [x',_K,q]
 have bk:x' p.succ=0:=by simp [x',_a4]
 have b4 : ∀ v:Fin d,v≠ p→ x' v.succ=(x v).succ:=fun v hv => by
   have b2:v.succ≠ p.succ:=fun h => hv (Fin.succ_injective _ h);simp [x',swap_apply_of_ne_of_ne b2 (Fin.succ_ne_zero v),_K]
 have b5 : ¬ (_u x).SameCycle p.succ 0:=_m x p;have b6 : ¬ (_u y).SameCycle u.succ 0:=_m y u
 have c4:fullCycleType x'+{oL x p}=fullCycleType x+{oL x p+1}:=by
   have h:=_n (_u x) b5;rw [_O,_C,_T] at h;have r:({oL x p,1}:Multiset ℕ)={oL x p}+{1}:=rfl;rw [r] at h;simpa [x',add_assoc,add_comm,add_left_comm] using h
 have c5:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_n (_u y) b6;rw [_O,_C,_T] at h;have r:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [r] at h;simpa [y',add_assoc,add_comm,add_left_comm] using h
 have l:x'.SameCycle p.succ 0 :=
   (_d (_u x) b5 0).mpr (Or.inr (SameCycle.refl _ 0))
 have a9:oL x' 0=oL x p+1:=by
   rw [← _b l,_L (_u x) b5,_C,_T]
 have m:y'.SameCycle u.succ 0 :=
   (_d (_u y) b6 0).mpr (Or.inr (SameCycle.refl _ 0))
 have aa:oL y' 0=oL y u+1:=by
   rw [← _b m,_L (_u y) b6,_C,_T]

 set z1:=swap (z q).succ (0:Fin (d+1)) * _u z;have ah : ¬ (_u z).SameCycle (z q).succ 0:=_m z (z q)
 have ab:oL z (z q)=L:=(_b ⟨1,by simp⟩).symm
 have a5:z1.SameCycle (z q).succ 0 :=
   (_t (_u z) ah 0).mpr (Or.inr (SameCycle.refl _ 0))
 have t:oL z1 0=L+1:=by
   rw [← _b a5,_af (_u z) ah,_C,_T,ab]
 have bl:fullCycleType z1+{L}=fullCycleType z+{L+1}:=by
   have h:=_M (_u z) ah;rw [_O,_C,_T,ab] at h;have r:({L,1}:Multiset ℕ)={L}+{1}:=rfl;rw [r] at h;simpa [z1,add_assoc,add_comm,add_left_comm] using h
 rcases _A z q with ⟨af,_,ag,_⟩
 have b : ∀ i : ℕ,1≤ i→ i≤ L→ (z1 ^ i) 0=((z ^ i) q).succ:=by
   intro i;induction i with
   | zero => intro h1;omega
   | succ i ih =>
     intro _ hle
     cases i with
     | zero => simp [z1,_a4]
     | succ i' =>
       rw [pow_succ',Perm.mul_apply,ih (by omega) (by omega)]
       have a0:(z ^ (i'+2)) q≠ z q:=by
         by_cases c8:i'+2 < L
         · intro bd
           have:=ag (i'+2) 1 c8 (by omega) (by simpa using bd)
           omega
         · have bm:i'+2=L:=by omega
           rw [bm,af];intro bd
           have:=ag 0 1 (by omega) (by omega) (by simpa using bd)
           omega
       have ac:((z ^ (i'+2)) q).succ≠ (z q).succ:=fun h => a0 (Fin.succ_injective _ h)
       have ai:z ((z ^ (i'+1)) q)=(z ^ (i'+2)) q:=by
         conv_rhs => rw [show i'+2=(i'+1)+1 by omega,pow_succ',Perm.mul_apply]
       rw [show z1 ((z ^ (i'+1)) q).succ=swap (z q).succ 0 (_u z ((z ^ (i'+1)) q).succ) from rfl,
         _K,ai,swap_apply_of_ne_of_ne ac (Fin.succ_ne_zero _)]
 set k:=L+1 - c1
 have bv:1≤ k:=by dsimp only [k,L,q];omega
 have c6:k < oL z1 0:=by rw [t];dsimp only [k,L,q];omega
 have am:(z1 ^ k) 0=u.succ:=b k bv (by dsimp only [k,L,q];omega)
 have a1:=_aa z1 0 k bv c6;dsimp only at a1
 have aq:swap (0:Fin (d+1)) ((z1 ^ k) 0) * z1=z':=by
   rw [am,swap_comm];simp [z',z1,mul_assoc]
 rw [aq,am,t] at a1;rcases a1 with ⟨av,ak,a6,e,aw,a2,a7⟩
 have b7:L+1 - k=c1:=by dsimp only [k,L,q];omega
 rw [b7] at a6 e a2
 have c7:fullCycleType z'+{L}=fullCycleType z+{c1,L+1 - c1}:=by
   have ar:fullCycleType z'+{L+1}+{L}=fullCycleType z1+{k,c1}+{L} :=
     congrArg (· + {L}) e
   have bn:fullCycleType z1+{k,c1}+{L}=(fullCycleType z1+{L})+{k,c1}:=by ac_rfl
   rw [bn,bl] at ar
   have b8:fullCycleType z'+{L+1}+{L}=(fullCycleType z'+{L})+{L+1}:=by ac_rfl
   have b9:fullCycleType z+{L+1}+{k,c1} =
       (fullCycleType z+{c1,k})+{L+1}:=by
     have hp:({k,c1}:Multiset ℕ)={c1,k} :=
       show k::ₘc1::ₘ0=c1::ₘk::ₘ0 from Multiset.cons_swap k c1 0
     rw [hp];ac_rfl
   rw [b8,b9] at ar;exact add_right_cancel ar
 have n:z'.SameCycle u.succ q.succ:=by
   have h:=(a2 (c1 - 1) (by omega)).2
   have bo:k+(c1 - 1)=L:=by omega
   rw [bo,b L (by omega) (le_refl L),af] at h
   exact h
 have as : ¬ z'.SameCycle 0 q.succ:=fun h => av (h.trans n.symm)
 have aj:oL z' q.succ=c1:=by rw [← _b n,a6]
 refine ⟨b1,bi,bj,bk,b4,c4,c5,c7,a9,l,?_,?_,
   aa,m,?_,?_,as,ak,aj,?_,?_,?_,?_⟩
 · intro v c9;have h1:(_u x).SameCycle p.succ v.succ:=(_s x p v).mpr c9;have ba:x'.SameCycle p.succ v.succ:=(_d (_u x) b5 v.succ).mpr (Or.inl h1);have o:x'.SameCycle 0 v.succ:=l.symm.trans ba
   exact ⟨o,by rw [← _b o,a9]⟩
 · intro v bq;have h1 : ¬ (_u x).SameCycle p.succ v.succ:=fun h => bq ((_s x p v).mp h)
   have h2 : ¬ (_u x).SameCycle (0:Fin (d+1)) v.succ:=fun h =>
     _m x v h.symm
   refine ⟨fun o => ?_,by rw [_r (_u x) h1 h2,_C],
     fun w => _a9 x p v w⟩
   rcases (_d (_u x) b5 v.succ).mp (l.trans o) with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro v ca;have h1:(_u y).SameCycle u.succ v.succ:=(_s y u v).mpr ca;have ba:y'.SameCycle u.succ v.succ:=(_d (_u y) b6 v.succ).mpr (Or.inl h1);have o:y'.SameCycle 0 v.succ:=m.symm.trans ba
   exact ⟨o,by rw [← _b o,aa]⟩
 · intro v br;have h1 : ¬ (_u y).SameCycle u.succ v.succ:=fun h => br ((_s y u v).mp h)
   have h2 : ¬ (_u y).SameCycle (0:Fin (d+1)) v.succ:=fun h =>
     _m y v h.symm
   refine ⟨fun o => ?_,by rw [_r (_u y) h1 h2,_C]⟩
   rcases (_d (_u y) b6 v.succ).mp (m.trans o) with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro bs
   have bb:u=z q:=by simp [u,bs]
   simp [z',bb]
 · intro j hj
   have h:=(a2 (c1 - 1 - j) (by omega)).2
   have bo:k+(c1 - 1 - j)=L - j:=by omega
   rw [bo,b (L - j) (by omega) (by omega)] at h
   exact n.symm.trans h
 · intro i cb cc;have h:=(aw i cc).2
   rw [b i cb (by omega)] at h
   exact h
 · intro v bt
   have ad : ¬ z.SameCycle (z q) v:=fun h =>
     bt ((SameCycle.trans ⟨1,by simp⟩ h))
   have h1 : ¬ (_u z).SameCycle (z q).succ v.succ:=fun h =>
     ad ((_s z (z q) v).mp h)
   have h2 : ¬ (_u z).SameCycle (0:Fin (d+1)) v.succ:=fun h =>
     _m z v h.symm
   have au : ¬ z1.SameCycle 0 v.succ:=by
     intro ba;rcases (_t (_u z) ah v.succ).mp (a5.trans ba) with ha | hb
     · exact h1 ha
     · exact h2 hb
   rcases a7 v.succ au with ⟨be,ax,ay,bf,az⟩
   have ae:oL z1 v.succ=oL z v:=by
     rw [_a3 (_u z) h1 h2,_C]
   have a0:z v≠ z q:=fun bd => ad (by
     have hv:z.SameCycle v (z v):=⟨1,by simp⟩
     rw [bd] at hv;exact hv.symm)
   have ac:(z v).succ≠ (z q).succ:=fun h => a0 (Fin.succ_injective _ h)
   have bc:z1 v.succ=(z v).succ:=by
     change swap (z q).succ 0 (_u z v.succ)=(z v).succ;rw [_K,swap_apply_of_ne_of_ne ac (Fin.succ_ne_zero _)]
   refine ⟨by rw [be,ae],ax,fun h => ay (n.trans h),
     fun w => (bf w.succ).trans (_az z (z q) v w),
     by rw [az,bc]⟩
private lemma _S :
   fullCycleType (swap (0:Fin 2) 1)={2}:=by
 apply _I (0:Fin 2);rcases _A (swap (0:Fin 2) 1) 0 with ⟨hpow,a,_,_⟩
 have h2:(swap (0:Fin 2) 1 ^ 2) 0=0:=by decide
 have h1:(swap (0:Fin 2) 1 ^ 1) 0≠ 0:=by decide
 have hle:oL (swap (0:Fin 2) 1) 0≤ 2:=Nat.le_of_dvd (by omega) (a 2 h2)
 have hpos:0 < oL (swap (0:Fin 2) 1) 0:=_aF _ _
 have hne1:oL (swap (0:Fin 2) 1) 0≠ 1:=fun h => h1 (by
   have:=(_x (swap (0:Fin 2) 1) 0).mp h;simp at this)
 omega
private lemma _aA :
   fullCycleType (1:Perm (Fin 2))={1,1}:=by
 ext m
 by_cases e:m=0
 · subst e;rw [_ab];decide
 · have a:0 < m:=Nat.pos_of_ne_zero e;apply Nat.eq_of_mul_eq_mul_left a;rw [_Q]
   have b : ∀ v:Fin 2,oL (1:Perm (Fin 2)) v=1:=fun v =>
     (_x (1:Perm (Fin 2)) v).mpr rfl
   by_cases d:m=1
   · subst d
     have hf:Finset.univ.filter (fun v:Fin 2 => oL (1:Perm (Fin 2)) v=1)=Finset.univ:=by
       ext v;simp [b v]
     rw [hf,card_univ,Fintype.card_fin];decide
   · have hf:Finset.univ.filter (fun v:Fin 2 => oL (1:Perm (Fin 2)) v=m) = ∅ := by
       ext v;simp [b v,Ne.symm d]
     rw [hf,Finset.card_empty]
     have hc:({1,1}:Multiset ℕ).count m=0:=by
       rw [insert_eq_cons,count_cons,count_singleton,if_neg d]
     rw [hc,mul_zero]
private lemma _bI {d : ℕ} {x y z:Perm (Fin d)}
   (u:x * y * z=1) (a6:Transitive x y z) (p:Fin d) :
   ∃ (x' y' z':Perm (Fin (d+2))) (ι : Fin d ↪ Fin (d+2)) (a:Fin (d+2)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+{2} ∧
     fullCycleType y'+{oL y (z p)}=fullCycleType y+{oL y (z p)+2} ∧
     fullCycleType z'+{oL z p}=fullCycleType z+{1,oL z p+1} ∧
     oL z' a=1 ∧ ¬ z'.SameCycle a (ι p)∧oL z' (ι p)=oL z p+1 ∧
     (∀ v:Fin d,x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,v≠ p→ z' (ι v) = ι (z v)) ∧
     (∀ v:Fin d,y.SameCycle (z p) v→ y'.SameCycle (ι (z p)) (ι v)∧oL y' (ι v)=oL y (z p)+2) ∧
     (∀ v:Fin d,¬ y.SameCycle (z p) v→ ¬ y'.SameCycle (ι (z p)) (ι v)∧oL y' (ι v)=oL y v) ∧
     (∀ v:Fin d,z.SameCycle p v→ z'.SameCycle (ι p) (ι v)∧oL z' (ι v)=oL z p+1 ∧
       ¬ z'.SameCycle a (ι v)) ∧
     (∀ v:Fin d,¬ z.SameCycle p v→ ¬ z'.SameCycle (ι p) (ι v) ∧ ¬ z'.SameCycle a (ι v) ∧
       oL z' (ι v)=oL z v∧(∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 let x2:Perm (Fin 2):=swap (0:Fin 2) 1;let y2:Perm (Fin 2):=swap (0:Fin 2) 1;let z2:Perm (Fin 2):=1
 have q:x2 * y2 * z2=1:=by simp [x2,y2,z2]
 have a0:Transitive x2 y2 z2:=by
   rw [_Z q];intro i j
   fin_cases i <;> fin_cases j
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨x2,subset_closure (by simp),by decide⟩
   · exact ⟨x2,subset_closure (by simp),by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 let i1:Fin (d+2):=finSumFinEquiv (Sum.inl p);let i2:Fin (d+2):=finSumFinEquiv (Sum.inr (0:Fin 2));let j1:Fin (d+2):=finSumFinEquiv (Sum.inl (z p));let j2:Fin (d+2):=finSumFinEquiv (Sum.inr (z2 0));let a:Fin (d+2):=finSumFinEquiv (Sum.inr (1:Fin 2))
 let ι : Fin d ↪ Fin (d+2) :=
   ⟨fun v => finSumFinEquiv (Sum.inl v),fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
 let x':=_e x x2;let y':=_e y y2 * swap j1 j2;let z':=_e z z2 * swap i1 i2;have a5:=_b8 u q a6 a0 p (0:Fin 2)
 have a7:fullCycleType x'=fullCycleType x+{2}:=by
   rw [_k,_S]
 have s : ¬ (_e y y2).SameCycle j1 j2:=_g y y2 (z p) (z2 0);have t : ¬ (_e z z2).SameCycle i1 i2:=_g z z2 p 0;have g:oL y2 (z2 0)=2:=_f _S _;have l:oL z2 (0:Fin 2)=1:=(_x z2 0).mpr rfl
 have a8:fullCycleType y'+{oL y (z p)}=fullCycleType y+{oL y (z p)+2}:=by
   have h:=_n (_e y y2) s;rw [_k,_S,_o,_G,g] at h;have r:({oL y (z p),2}:Multiset ℕ)={oL y (z p)}+{2}:=rfl;rw [r] at h;simpa [y',add_assoc,add_comm,add_left_comm] using h
 have a9:fullCycleType z'+{oL z p}=fullCycleType z+{1,oL z p+1}:=by
   have h:=_n (_e z z2) t;rw [_k,_aA,_o,_G,l] at h
   have aa:({oL z p,1}:Multiset ℕ)={oL z p}+{1}:=by
     rw [insert_eq_cons,← _a];ac_rfl
   have ab:({1,1}:Multiset ℕ)={1}+{1}:=by
     rw [insert_eq_cons,← _a]
   have ac:({1,oL z p+1}:Multiset ℕ)={1}+{oL z p+1}:=by
     rw [insert_eq_cons,← _a];ac_rfl
   rw [aa,ab] at h
   have h2:(fullCycleType z'+{oL z p})+{1}=(fullCycleType z+{1,oL z p+1})+{1}:=by
     rw [ac]
     calc (fullCycleType z'+{oL z p})+{1}
         = fullCycleType (_e z z2 * swap i1 i2)+({oL z p}+{1}):=by ac_rfl
       _=fullCycleType z+({1}+{1})+{oL z p+1}:=h
       _=(fullCycleType z+({1}+{oL z p+1}))+{1}:=by ac_rfl
   exact add_right_cancel h2
 have b : ¬ (_e z z2).SameCycle i1 a:=_g z z2 p 1
 have e : ¬ (_e z z2).SameCycle i2 a:=by
   rw [_W];intro ⟨k,hk⟩;simp [z2] at hk
 have o:oL z' a=1:=by
   rw [_r (_e z z2) b e,_G];exact (_x z2 1).mpr rfl
 have m : ¬ z'.SameCycle a (ι p):=fun h => by
   have:=(_j (_e z z2) b e (y:=i1)).mp h;exact b this.symm
 have f:oL z' (ι p)=oL z p+1:=by
   rw [show z'=_e z z2 * swap i1 i2 from rfl,show ι p=i1 from rfl,
     _L (_e z z2) t,_o,_G,l]
 refine ⟨x',y',z',ι,a,a5.1,a5.2,a7,a8,a9,o,m,f,
   ?_,?_,?_,?_,?_,?_⟩
 · intro v;exact ⟨_v x x2 v,_o x x2 v,fun w => _h x x2 v w⟩
 · intro v hv;have a1 : ι v≠ i1:=fun h => hv (ι.injective h);have a2 : ι v≠ i2:=fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);change _e z z2 (swap i1 i2 (ι v)) = ι (z v);rw [swap_apply_of_ne_of_ne a1 a2];exact _v z z2 v
 · intro v ad;have h1:(_e y y2).SameCycle j1 (ι v):=(_h y y2 (z p) v).mpr ad;have n:y'.SameCycle j1 (ι v):=(_d (_e y y2) s (ι v)).mpr (Or.inl h1);refine ⟨n,?_⟩;rw [← _b n,_L (_e y y2) s,_o,_G,g]
 · intro v a3
   have h1 : ¬ (_e y y2).SameCycle j1 (ι v):=fun h =>
     a3 ((_h y y2 (z p) v).mp h)
   have h2 : ¬ (_e y y2).SameCycle j2 (ι v):=fun h =>
     _g y y2 v (z2 0) h.symm
   refine ⟨fun n => ?_,by rw [_r (_e y y2) h1 h2];exact _o y y2 v⟩
   rcases (_d (_e y y2) s (ι v)).mp n with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro v ae;have h1:(_e z z2).SameCycle i1 (ι v):=(_h z z2 p v).mpr ae;have n:z'.SameCycle i1 (ι v):=(_d (_e z z2) t (ι v)).mpr (Or.inl h1);refine ⟨n,?_,fun ha => m (ha.trans n.symm)⟩;rw [← _b n];exact f
 · intro v a4
   have h1 : ¬ (_e z z2).SameCycle i1 (ι v):=fun h =>
     a4 ((_h z z2 p v).mp h)
   have h2 : ¬ (_e z z2).SameCycle i2 (ι v):=fun h =>
     _g z z2 v 0 h.symm
   refine ⟨fun n => ?_,fun ha => ?_,
     by rw [_r (_e z z2) h1 h2];exact _o z z2 v,fun w => ?_⟩
   · rcases (_d (_e z z2) t (ι v)).mp n with ha | hb
     · exact h1 ha
     · exact h2 hb
   · exact _g z z2 v 1
       ((_j (_e z z2) b e (y := ι v)).mp ha).symm
   · exact (_j (_e z z2) h1 h2).trans (_h z z2 v w)
private lemma _by {d : ℕ} {x y z:Perm (Fin d)}
   (a6:x * y * z=1) (ai:Transitive x y z) (q:Fin d) (m : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+m))) (ι : Fin d ↪ Fin (d+m)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'+{oL x q}=fullCycleType x+{oL x q+m} ∧
     fullCycleType y'=fullCycleType y+Multiset.replicate m 1 ∧
     fullCycleType z'+{oL z q}=fullCycleType z+{oL z q+m} ∧
     oL x' (ι q)=oL x q+m∧oL z' (ι q)=oL z q+m ∧
     (∀ v:Fin d,x.SameCycle q v→ x'.SameCycle (ι q) (ι v)∧oL x' (ι v)=oL x q+m) ∧
     (∀ v:Fin d,¬ x.SameCycle q v→ ¬ x'.SameCycle (ι q) (ι v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,oL y' (ι v)=oL y v ∧
       (∀ w:Fin d,y'.SameCycle (ι v) (ι w)↔y.SameCycle v w)) ∧
     (∀ v:Fin d,z.SameCycle q v→ z'.SameCycle (ι q) (ι v)∧oL z' (ι v)=oL z q+m) ∧
     (∀ v:Fin d,¬ z.SameCycle q v→ ¬ z'.SameCycle (ι q) (ι v)∧oL z' (ι v)=oL z v ∧
       (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 induction m with
 | zero =>
   refine ⟨x,y,z,Function.Embedding.refl _,a6,ai,by simp,by simp,by simp,
     by simp,by simp,fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun v hv => ⟨hv,rfl,fun _ => Iff.rfl⟩,
     fun v => ⟨rfl,fun _ => Iff.rfl⟩,
     fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun v hv => ⟨hv,rfl,fun _ => Iff.rfl⟩⟩
 | succ m ih =>
   rcases ih with ⟨xm,ym,zm,ιm,r,ae,af,ag,ah,a1,s,
     hx_same,hx_diff,hy_all,hz_same,hz_diff⟩
   set qm := ιm q;set um:=zm qm
   rcases _ct r ae um with
     ⟨a0,a2,a3,a4,a5,_,_,_,k,e,p⟩
   set x':=_u xm * swap (ym um).succ (0:Fin (d+m+1));set y':=_u ym;set z':=swap um.succ (0:Fin (d+m+1)) * _u zm
   have a7:ym um=xm⁻¹ qm:=by
     have h1:ym * zm=xm⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using r)
     have h2:(ym * zm) qm=xm⁻¹ qm:=by rw [h1]
     simpa [um,Perm.mul_apply] using h2
   have b:xm.SameCycle (ym um) qm:=by
     rw [a7];exact ⟨1,by simp⟩
   have a:zm.SameCycle um qm:=⟨-1,by simp [um,_P]⟩
   have f:oL xm (ym um)=oL x q+m:=by rw [_b b,a1]
   have l:oL zm um=oL z q+m:=by rw [_b a,s]
   have a8:fullCycleType x'+{oL x q}=fullCycleType x+{oL x q+(m+1)}:=by
     have h1:=a3;rw [f] at h1
     have h2:fullCycleType x'+{oL x q+m}+{oL x q} =
         fullCycleType xm+{oL x q+m+1}+{oL x q}:=congrArg (· + {oL x q}) h1
     have h3:fullCycleType xm+{oL x q+m+1}+{oL x q} =
         (fullCycleType xm+{oL x q})+{oL x q+(m+1)}:=by
       rw [show oL x q+m+1=oL x q+(m+1) by omega];ac_rfl
     rw [h3,af] at h2
     have h4:(fullCycleType x'+{oL x q})+{oL x q+m} =
         (fullCycleType x+{oL x q+(m+1)})+{oL x q+m}:=by
       calc (fullCycleType x'+{oL x q})+{oL x q+m}
           = fullCycleType x'+{oL x q+m}+{oL x q}:=by ac_rfl
         _=fullCycleType x+{oL x q+m}+{oL x q+(m+1)}:=h2
         _=(fullCycleType x+{oL x q+(m+1)})+{oL x q+m}:=by ac_rfl
     exact add_right_cancel h4
   have a9:fullCycleType y'=fullCycleType y+Multiset.replicate (m+1) 1:=by
     rw [a4,ag,replicate_succ,← _a];ac_rfl
   have aa:fullCycleType z'+{oL z q}=fullCycleType z+{oL z q+(m+1)}:=by
     have h1:=a5;rw [l] at h1
     have h2:fullCycleType z'+{oL z q+m}+{oL z q} =
         fullCycleType zm+{oL z q+m+1}+{oL z q}:=congrArg (· + {oL z q}) h1
     have h3:fullCycleType zm+{oL z q+m+1}+{oL z q} =
         (fullCycleType zm+{oL z q})+{oL z q+(m+1)}:=by
       rw [show oL z q+m+1=oL z q+(m+1) by omega];ac_rfl
     rw [h3,ah] at h2
     have h4:(fullCycleType z'+{oL z q})+{oL z q+m} =
         (fullCycleType z+{oL z q+(m+1)})+{oL z q+m}:=by
       calc (fullCycleType z'+{oL z q})+{oL z q+m}
           = fullCycleType z'+{oL z q+m}+{oL z q}:=by ac_rfl
         _=fullCycleType z+{oL z q+m}+{oL z q+(m+1)}:=h2
         _=(fullCycleType z+{oL z q+(m+1)})+{oL z q+m}:=by ac_rfl
     exact add_right_cancel h4
   let ι':Fin d ↪ Fin (d+(m+1)) :=
     ιm.trans ⟨Fin.succ,Fin.succ_injective _⟩
   have t : ¬ (_u xm).SameCycle (ym um).succ 0:=_m xm (ym um)
   have j : ∀ v:Fin (d+m),xm.SameCycle qm v →
       x'.SameCycle qm.succ v.succ∧oL x' v.succ=oL x q+(m+1):=by
     intro v hv
     have h1:(_u xm).SameCycle (ym um).succ v.succ :=
       (_s xm (ym um) v).mpr (b.trans hv)
     have h2:x'.SameCycle (ym um).succ v.succ :=
       (_d (_u xm) t v.succ).mpr (Or.inl h1)
     have aj:x'.SameCycle (ym um).succ qm.succ :=
       (_d (_u xm) t qm.succ).mpr (Or.inl ((_s xm (ym um) qm).mpr b))
     refine ⟨aj.symm.trans h2,?_⟩;rw [← _b h2,_L (_u xm) t,_C,_T,f];omega
   have n:oL x' (ι' q)=oL x q+(m+1):=(j qm (SameCycle.refl _ _)).2;have g:z'.SameCycle um.succ qm.succ:=(e qm a).2
   have o:oL z' (ι' q)=oL z q+(m+1):=by
     have:=(e qm a).1;simpa [ι',qm,s,add_assoc] using this
   refine ⟨x',y',z',ι',a0,a2,a8,a9,aa,n,o,
     ?_,?_,?_,?_,?_⟩
   · intro v hv;exact j (ιm v) (hx_same v hv).1
   · intro v ad;have i:=hx_diff v ad
     have ab : ¬ (_u xm).SameCycle (ym um).succ (ιm v).succ:=fun h =>
       i.1 (b.symm.trans ((_s xm (ym um) (ιm v)).mp h))
     have ac : ¬ (_u xm).SameCycle (0:Fin (d+m+1)) (ιm v).succ:=fun h =>
       _m xm (ιm v) h.symm
     refine ⟨fun hsc => i.1 ((_a9 xm (ym um) qm (ιm v)).mp hsc),
       by
         show oL (_u xm * swap (ym um).succ 0) (ιm v).succ=oL x v
         rw [_r (_u xm) ab ac,_C,i.2.1],
       fun w => (_a9 xm (ym um) (ιm v) (ιm w)).trans (i.2.2 w)⟩
   · intro v;have h1:=hy_all v;have h2:=p (ιm v)
     exact ⟨by rw [show ι' v=(ιm v).succ from rfl,h2.1,h1.1],
       fun w => (h2.2 (ιm w)).trans (h1.2 w)⟩
   · intro v hv;have h1:=hz_same v hv;have h2:=e (ιm v) (a.trans h1.1)
     exact ⟨g.symm.trans h2.2,by rw [show ι' v=(ιm v).succ from rfl,h2.1,h1.2];omega⟩
   · intro v ad;have h1:=hz_diff v ad;have u : ¬ zm.SameCycle um (ιm v):=fun h => h1.1 (a.symm.trans h);have h2:=k (ιm v) u
     refine ⟨fun hsc => h2.2 (g.trans hsc),
       by rw [show ι' v=(ιm v).succ from rfl,h2.1,h1.2.1],
       fun w => (_az zm um (ιm v) (ιm w)).trans (h1.2.2 w)⟩
private lemma _bi {d : ℕ} {x y z:Perm (Fin d)}
   (c6:x * y * z=1) (d1:Transitive x y z)
   (u:Fin d) (d0:x u≠ u) :
   ∃ (x' y' z':Perm (Fin (d+2))) (ι : Fin d ↪ Fin (d+2)) (a b:Fin (d+2)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+{2} ∧
     fullCycleType y'=fullCycleType y+{2} ∧
     x' (ι u)=a∧x' a = ι u∧oL x' (ι u)=2∧x' b = ι (x u) ∧
     (∀ v:Fin d,v≠ u→ ¬ x'.SameCycle (ι u) (ι v)) ∧
     ¬ x'.SameCycle (ι u) b ∧
     (∀ v:Fin d,b≠ ι v) ∧
     (∀ v:Fin d,v≠ u→ (x v≠ u→ x' (ι v) = ι (x v))∧(x v=u→ x' (ι v)=b)) ∧
     (∀ v:Fin d,x.SameCycle u v →
       let f_v:=if v=u then b else ι v
       oL x' f_v=oL x u∧x'.SameCycle (ι (x u)) f_v∧z'.SameCycle (ι v) f_v ∧
       ¬ x'.SameCycle (ι u) f_v) ∧
     (∀ v:Fin d,¬ x.SameCycle u v→ x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,oL y' (ι v)=oL y v ∧
       (∀ w:Fin d,y'.SameCycle (ι v) (ι w)↔y.SameCycle v w)) ∧
     z'.SameCycle (ι u) b∧z'.SameCycle (ι (x u)) a ∧
     (z.SameCycle u (x u) →
       fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+2} ∧
       z'.SameCycle (ι u) a∧oL z' (ι u)=oL z u+2 ∧
       (∀ v:Fin d,z.SameCycle u v→ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z u+2) ∧
       (∀ v:Fin d,¬ z.SameCycle u v→ ¬ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z v ∧
         (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w))) ∧
     (¬ z.SameCycle u (x u) →
       fullCycleType z'+{oL z u,oL z (x u)}=fullCycleType z+{oL z u+1,oL z (x u)+1} ∧
       ¬ z'.SameCycle (ι u) (ι (x u)) ∧ ¬ z'.SameCycle (ι u) a ∧
       oL z' (ι u)=oL z u+1∧oL z' (ι (x u))=oL z (x u)+1 ∧
       (∀ v:Fin d,z.SameCycle u v→ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z u+1) ∧
       (∀ v:Fin d,z.SameCycle (x u) v→ z'.SameCycle (ι (x u)) (ι v)∧oL z' (ι v)=oL z (x u)+1) ∧
       (∀ v:Fin d,¬ z.SameCycle u v→ ¬ z.SameCycle (x u) v →
         ¬ z'.SameCycle (ι u) (ι v) ∧ ¬ z'.SameCycle (ι (x u)) (ι v) ∧
         oL z' (ι v)=oL z v∧(∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w))):=by
 let ι : Fin d ↪ Fin (d+2) :=
   ⟨fun v => finSumFinEquiv (Sum.inl v),fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
 let a:Fin (d+2):=finSumFinEquiv (Sum.inr (0:Fin 2));let b:Fin (d+2):=finSumFinEquiv (Sum.inr (1:Fin 2));let a6:Perm (Fin 2):=swap (0:Fin 2) 1;let s1:=swap (ι u) b;let s2:=swap (ι (x u)) a;let x1:=_e x a6;let x2:=s1 * x1;let x':=s2 * x2;let y':=_e y a6;let z0:=_e z (1:Perm (Fin 2));let z1:=z0 * s1;let z':=z1 * s2
 have c7:a≠ b:=fun h => by
   have:=Sum.inr.inj (finSumFinEquiv.injective h);exact absurd this (by decide)
 have a1 : ∀ w:Fin d,ι w≠ a:=fun w h => Sum.inl_ne_inr (finSumFinEquiv.injective h);have m : ∀ w:Fin d,ι w≠ b:=fun w h => Sum.inl_ne_inr (finSumFinEquiv.injective h);have ad : ι u≠ ι (x u):=fun h => d0 (ι.injective h).symm
 have c8:x' * y' * z'=1:=by
   have d2:x1 * y'=_e (x * y) 1:=by
     rw [← _as];simp [a6]
   have c9:_e (x * y) (1:Perm (Fin 2)) * z0=1:=by
     rw [show z0=_e z 1 from rfl,← _as,mul_one,c6,_b3]
   calc x' * y' * z'
       = s2 * s1 * ((x1 * y') * z0) * s1 * s2:=by simp only [x',x2,z',z1,mul_assoc]
     _=s2 * s1 * 1 * s1 * s2:=by rw [d2,c9]
     _=s2 * (s1 * s1) * s2:=by simp only [mul_one,mul_assoc]
     _=1:=by simp [s1,s2]
 have ax:z' (ι u)=b:=by
   change z0 (s1 (s2 (ι u)))=b;rw [swap_apply_of_ne_of_ne ad (a1 u),swap_apply_left];exact _F z 1 1
 have ca:z' b = ι (z u):=by
   change z0 (s1 (s2 b)) = ι (z u);rw [swap_apply_of_ne_of_ne (m (x u)).symm c7.symm,swap_apply_right];exact _v z 1 u
 have bk:z' (ι (x u))=a:=by
   change z0 (s1 (s2 (ι (x u))))=a;rw [swap_apply_left,swap_apply_of_ne_of_ne (a1 u).symm c7];exact _F z 1 0
 have cb:z' a = ι (z (x u)):=by
   change z0 (s1 (s2 a)) = ι (z (x u));rw [swap_apply_right,swap_apply_of_ne_of_ne ad.symm (m (x u))];exact _v z 1 (x u)
 have as : ∀ w:Fin d,w≠ u→ w≠ x u→ z' (ι w) = ι (z w):=by
   intro w hwu hwxu;have h1 : ι w≠ ι (x u):=fun h => hwxu (ι.injective h);have h2 : ι w≠ ι u:=fun h => hwu (ι.injective h);change z0 (s1 (s2 (ι w))) = ι (z w);rw [swap_apply_of_ne_of_ne h1 (a1 w),swap_apply_of_ne_of_ne h2 (m w)];exact _v z 1 w
 have cn:Transitive x' y' z':=by
   rw [_B c8];have bl:=(_B c6).mp d1;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d+2))))
   have bc:y' ∈ G:=subset_closure (by simp)
   have a7:z' ∈ G:=subset_closure (by simp)
   have bd : ∀ w:Fin d,
       (∃ g ∈ G,g (ι w) = ι (y w))∧(∃ g ∈ G,g (ι w) = ι (z w)):=by
     intro w;refine ⟨⟨y',bc,_v y a6 w⟩,?_⟩
     by_cases hwu:w=u
     · subst hwu
       exact ⟨z' * z',G.mul_mem a7 a7,by simp [ax,ca]⟩
     · by_cases hwxu:w=x u
       · subst hwxu
         exact ⟨z' * z',G.mul_mem a7 a7,by simp [bk,cb]⟩
       · exact ⟨z',a7,as w hwu hwxu⟩
   have cc : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ w:Fin d,∃ g ∈ G,g (ι w) = ι (g0 w):=by
     intro g0 cs
     induction cs using closure_induction with
     | mem s hs =>
       intro w;rcases hs with rfl | rfl
       · exact (bd w).1
       · exact (bd w).2
     | one => intro w;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro w;rcases ih2 w with ⟨g2,cw,h2⟩;rcases ih1 (f2 w) with ⟨g1,cx,h1⟩
       exact ⟨g1 * g2,G.mul_mem cx cw,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro w;rcases ih (f⁻¹ w) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (ι (f⁻¹ w)) = ι w:=by simpa using h
       rw [← h',_P g]
   have ay : ∀ v:Fin (d+2),∃ g ∈ G,g (ι u)=v:=by
     intro v;obtain ⟨sv,rfl⟩:=finSumFinEquiv.surjective v
     cases sv with
     | inl w =>
       rcases bl u w with ⟨g0,cs,d7⟩;rcases cc g0 cs u with ⟨g,hg,d8⟩
       exact ⟨g,hg,by rw [d8,d7];rfl⟩
     | inr j =>
       fin_cases j
       · refine ⟨y' * z',G.mul_mem bc a7,?_⟩;rw [Perm.mul_apply,ax];change _e y a6 (finSumFinEquiv (Sum.inr 1))=finSumFinEquiv (Sum.inr 0);rw [_F];rfl
       · exact ⟨z',a7,ax⟩
   intro v1 v2;rcases ay v1 with ⟨g1,cx,h1⟩;rcases ay v2 with ⟨g2,cw,h2⟩
   exact ⟨g2 * g1⁻¹,G.mul_mem cw (G.inv_mem cx),by simp [← h1,h2]⟩

 have d3:fullCycleType y'=fullCycleType y+{2}:=by
   rw [_k,_S]
 have bm : ∀ v:Fin d,oL y' (ι v)=oL y v ∧
     (∀ w:Fin d,y'.SameCycle (ι v) (ι w)↔y.SameCycle v w):=fun v =>
   ⟨_o y a6 v,fun w => _h y a6 v w⟩

 have b3 : ¬ x1.SameCycle (ι u) b:=_g x a6 u 1
 have al:oL x1 b=2:=by
   rw [_G];exact _f _S 1
 have bn:x1.SameCycle b a:=(_W x a6 1 0).mpr ⟨1,by decide⟩
 have ah:x2.SameCycle (ι u) a :=
   (_t x1 b3 a).mpr (Or.inr bn)
 have am:oL x2 a=oL x u+2:=by
   rw [← _b ah,_af x1 b3,
     show oL x1 (ι u)=oL x u from _o x a6 u,al]
 have be:x2 a = ι u:=by
   change s1 (x1 a) = ι u
   have h1:x1 a=b:=by change _e x a6 (finSumFinEquiv (Sum.inr 0))=b;rw [_F];rfl
   rw [h1,swap_apply_right]
 have bf:x2 (ι u) = ι (x u):=by
   change s1 (x1 (ι u)) = ι (x u)
   rw [show x1 (ι u) = ι (x u) from _v x a6 u,
     swap_apply_of_ne_of_ne ad.symm (m (x u))]
 have a8:(x2 ^ 2) a = ι (x u):=by
   rw [pow_two,Perm.mul_apply,be,bf]
 have bo:2≤ oL x u:=by
   have hpos:=_aF x u;have hne1:oL x u≠ 1:=fun h => d0 ((_x x u).mp h);omega
 have ak:=_aa x2 a 2 (by omega) (by rw [am];omega)
 dsimp only at ak
 have bp:swap a ((x2 ^ 2) a) * x2=x':=by
   rw [a8,swap_comm]
 rw [bp,a8,am,show oL x u+2 - 2=oL x u by omega] at ak
 rcases ak with ⟨cm,ba,aj,av,c4,bb,aw⟩
 have co:fullCycleType x2+{oL x u}=fullCycleType x+{oL x u+2}:=by
   have h:=_M x1 b3
   rw [show fullCycleType x1=fullCycleType x+fullCycleType a6 from _k x a6,
     _S,show oL x1 (ι u)=oL x u from _o x a6 u,al] at h
   have hp:({oL x u,2}:Multiset ℕ)={oL x u}+{2}:=rfl;rw [hp] at h;simpa [x2,add_assoc,add_comm,add_left_comm] using h
 have d4:fullCycleType x'=fullCycleType x+{2}:=by
   have h1:fullCycleType x'+{oL x u+2}+{oL x u} =
       fullCycleType x2+{2,oL x u}+{oL x u}:=congrArg (· + {oL x u}) av
   have h2:fullCycleType x2+{2,oL x u}+{oL x u} =
       (fullCycleType x2+{oL x u})+{2,oL x u}:=by ac_rfl
   rw [h2,co] at h1;have hp:({2,oL x u}:Multiset ℕ)={2}+{oL x u}:=rfl;rw [hp] at h1
   have h3:fullCycleType x'+({oL x u+2}+{oL x u}) =
       (fullCycleType x+{2})+({oL x u+2}+{oL x u}):=by
     calc fullCycleType x'+({oL x u+2}+{oL x u})
         = fullCycleType x'+{oL x u+2}+{oL x u}:=by ac_rfl
       _=fullCycleType x+{oL x u+2}+({2}+{oL x u}):=h1
       _=(fullCycleType x+{2})+({oL x u+2}+{oL x u}):=by ac_rfl
   exact add_right_cancel h3
 have bg:x' a = ι u:=by
   have h:=(c4 1 (by omega)).1
   simpa [be] using h
 have bh:x' (ι u)=a:=by
   change s2 (x2 (ι u))=a;rw [bf,swap_apply_left]
 have bi:x' b = ι (x u):=by
   change s2 (s1 (x1 b)) = ι (x u)
   have h1:x1 b=a:=by change _e x a6 (finSumFinEquiv (Sum.inr 1))=a;rw [_F];rfl
   rw [h1,swap_apply_of_ne_of_ne (a1 u).symm c7,swap_apply_right]
 have an:oL x' (ι u)=2:=by
   have a2:x'.SameCycle a (ι u):=⟨1,by simp [bg]⟩
   rw [← _b a2,ba]
 have aa : ∀ w:Fin (d+2),x'.SameCycle (ι u) w→ w = ι u∨w=a:=by
   intro w a2;have az:w ∈ _J x' (ι u):=_y.mpr a2;rw [(_A x' (ι u)).2.2.2,an,mem_image] at az;rcases az with ⟨i,hi,rfl⟩;have hi2:i < 2:=mem_range.mp hi
   cases i with
   | zero => left;rfl
   | succ i' =>
     cases i' with
     | zero => right;simpa using bh
     | succ _ => omega
 have b0 : ∀ v:Fin d,v≠ u→ ¬ x'.SameCycle (ι u) (ι v):=fun v hv a2 => by
   rcases aa (ι v) a2 with h1 | h2
   · exact hv (ι.injective h1)
   · exact a1 v h2
 have b1 : ¬ x'.SameCycle (ι u) b:=fun a2 => by
   rcases aa b a2 with h1 | h2
   · exact m u h1.symm
   · exact c7.symm h2
 have ao : ∀ v:Fin d,v≠ u →
     (x v≠ u→ x' (ι v) = ι (x v))∧(x v=u→ x' (ι v)=b):=by
   intro v hv;have bq:x v≠ x u:=fun h => hv (x.injective h);have br : ι (x v)≠ ι (x u):=fun h => bq (ι.injective h);constructor
   · intro cj;have bs : ι (x v)≠ ι u:=fun h => cj (ι.injective h);change s2 (s1 (x1 (ι v))) = ι (x v)
     rw [show x1 (ι v) = ι (x v) from _v x a6 v,
       swap_apply_of_ne_of_ne bs (m (x v)),
       swap_apply_of_ne_of_ne br (a1 (x v))]
   · intro cj;change s2 (s1 (x1 (ι v)))=b
     rw [show x1 (ι v) = ι (x v) from _v x a6 v,
       cj,swap_apply_left,swap_apply_of_ne_of_ne (m (x u)).symm c7.symm]

 have n : ¬ z0.SameCycle (ι u) b:=_g z 1 u 1
 have ap:oL z0 b=1:=by rw [_G];exact (_x (1:Perm (Fin 2)) 1).mpr rfl
 have b4:oL z0 a=1:=by rw [_G];exact (_x (1:Perm (Fin 2)) 0).mpr rfl
 have l : ¬ z0.SameCycle (ι u) a:=_g z 1 u 0
 have p : ¬ z0.SameCycle b a:=by
   rw [_W];intro ⟨k,hk⟩;simp at hk
 have e : ¬ z1.SameCycle (ι (x u)) a:=by
   intro a2;have h1:=(_j z0 l p (y := ι (x u))).mp a2.symm;exact _g z 1 (x u) 0 h1.symm
 have a3:oL z1 a=1:=by
   rw [_r z0 l p,b4]
 have ab:z1.SameCycle (ι u) b :=
   (_d z0 n b).mpr (Or.inr (SameCycle.refl _ _))
 have ac:z'.SameCycle (ι u) b:=by
   by_cases cr:z1.SameCycle (ι (x u)) (ι u)
   · have h1:=(_d z1 e (ι u)).mpr (Or.inl cr);have h2:=(_d z1 e b).mpr (Or.inl (cr.trans ab));exact h1.symm.trans h2
   · have h1 : ¬ z1.SameCycle a (ι u):=fun h => e (by
       have:=(_j z0 l p (y := ι u)).mp h
       exact absurd this.symm l)
     exact (_j z1 cr h1).mpr ab
 have r:z'.SameCycle (ι (x u)) a :=
   (_d z1 e a).mpr (Or.inr (SameCycle.refl _ _))

 have b5 : ∀ v:Fin d,x.SameCycle u v →
     let f_v:=if v=u then b else ι v
     oL x' f_v=oL x u∧x'.SameCycle (ι (x u)) f_v∧z'.SameCycle (ι v) f_v ∧
     ¬ x'.SameCycle (ι u) f_v:=by
   intro v cj;dsimp only
   by_cases cl:v=u
   · rw [cl];simp only [ite_true]
     have bj:x'.SameCycle (ι (x u)) b:=(SameCycle.symm ⟨1,by simp [bi]⟩)
     exact ⟨by rw [← _b bj,aj],bj,ac,b1⟩
   · simp only [if_neg cl];have az:v ∈ _J x u:=_y.mpr cj;rcases _A x u with ⟨_,_,c5,cy⟩;rw [cy,mem_image] at az;rcases az with ⟨j,hj,rfl⟩;have cp:j < oL x u:=mem_range.mp hj
     have cd:1≤ j:=by
       cases j with
       | zero => exact absurd rfl cl
       | succ _ => omega
     have b2 : ∀ t : ℕ,1≤ t→ t < oL x u→ (x2 ^ (t+1)) a = ι ((x ^ t) u):=by
       intro t;induction t with
       | zero => intro h1;omega
       | succ t ih =>
         intro _ ct
         cases t with
         | zero => simpa using a8
         | succ t' =>
           rw [show t'+1+1+1=(t'+1+1)+1 by omega,pow_succ',Perm.mul_apply,
             ih (by omega) (by omega)]
           have bt:(x ^ (t'+1+1)) u≠ u:=fun heq => by
             have:=c5 (t'+1+1) 0 ct (by omega) heq;omega
           have ce : ι ((x ^ (t'+1+1)) u)≠ ι u:=fun h => bt (ι.injective h)
           have b6:x ((x ^ (t'+1)) u)=(x ^ (t'+1+1)) u:=by
             conv_rhs => rw [pow_succ',Perm.mul_apply]
           change s1 (x1 (ι ((x ^ (t'+1)) u))) = ι ((x ^ (t'+1+1)) u)
           rw [show x1 (ι ((x ^ (t'+1)) u)) = ι (x ((x ^ (t'+1)) u)) from _v x a6 _,
             b6,swap_apply_of_ne_of_ne ce (m _)]
     have aq:x'.SameCycle (ι (x u)) (ι ((x ^ j) u)):=by
       have h:=(bb (j - 1) (by omega)).2
       rw [show 2+(j - 1)=j+1 by omega,b2 j cd cp] at h
       exact h
     exact ⟨by rw [← _b aq,aj],aq,SameCycle.refl _ _,b0 _ cl⟩
 have b7 : ∀ v:Fin d,¬ x.SameCycle u v→ x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
     (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w):=by
   intro v c3;have h1 : ¬ x1.SameCycle (ι u) (ι v):=fun h => c3 ((_h x a6 u v).mp h);have h2 : ¬ x1.SameCycle b (ι v):=fun h => _g x a6 v 1 h.symm
   have bu : ¬ x2.SameCycle a (ι v):=fun h => by
     rcases (_t x1 b3 (ι v)).mp (ah.trans h) with ha | hb
     · exact h1 ha
     · exact h2 hb
   rcases aw (ι v) bu with ⟨ck,_,_,aq,cz⟩;have cf:v≠ u:=fun heq => c3 (heq ▸ SameCycle.refl _ _)
   have bv:x v≠ u:=fun heq => c3 (heq ▸ ⟨-1,by simp [_P]⟩)
   refine ⟨(ao v cf).1 bv,
     by rw [ck,_a3 x1 h1 h2,show oL x1 (ι v)=oL x v from _o x a6 v],fun w => ?_⟩
   exact (aq (ι w)).trans ((_V x1 h1 h2).trans (_h x a6 v w))

 have cg:fullCycleType z1+{oL z u}=fullCycleType z+{1,oL z u+1}:=by
   have h:=_n z0 n
   rw [show fullCycleType z0=fullCycleType z+fullCycleType (1:Perm (Fin 2)) from _k z 1,
     _aA,show oL z0 (ι u)=oL z u from _o z 1 u,ap] at h
   have ch:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=by
     rw [insert_eq_cons,← _a];ac_rfl
   have ci:({1,1}:Multiset ℕ)={1}+{1}:=by
     rw [insert_eq_cons,← _a]
   have cq:({1,oL z u+1}:Multiset ℕ)={1}+{oL z u+1}:=by
     rw [insert_eq_cons,← _a];ac_rfl
   rw [ch,ci] at h
   have h2:(fullCycleType z1+{oL z u})+{1}=(fullCycleType z+{1,oL z u+1})+{1}:=by
     rw [cq]
     calc (fullCycleType z1+{oL z u})+{1}
         = fullCycleType (z0 * swap (ι u) b)+({oL z u}+{1}):=by ac_rfl
       _=fullCycleType z+({1}+{1})+{oL z u+1}:=h
       _=(fullCycleType z+({1}+{oL z u+1}))+{1}:=by ac_rfl
   exact add_right_cancel h2
 have ar:oL z1 (ι u)=oL z u+1:=by
   rw [_L z0 n,show oL z0 (ι u)=oL z u from _o z 1 u,ap]
 refine ⟨x',y',z',ι,a,b,c8,cn,d4,d3,bh,bg,an,bi,
   b0,b1,fun v => (m v).symm,ao,b5,b7,bm,ac,r,?_,?_⟩
 · intro b8
   have a4:z1.SameCycle (ι u) (ι (x u)) :=
     (_d z0 n (ι (x u))).mpr (Or.inl ((_h z 1 u (x u)).mpr b8))
   have o:oL z1 (ι (x u))=oL z u+1:=by rw [← _b a4,ar]
   have bw:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+2}:=by
     have h:=_n z1 e;rw [o,a3] at h
     have ch:({oL z u+1,1}:Multiset ℕ)={oL z u+1}+{1}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     have ci:({1,oL z u+1}:Multiset ℕ)={1}+{oL z u+1}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     rw [ch,show oL z u+1+1=oL z u+2 by omega] at h
     have h2:fullCycleType z'+({oL z u+1}+{1})+{oL z u} =
         fullCycleType z1+{oL z u+2}+{oL z u}:=congrArg (· + {oL z u}) h
     have h3:fullCycleType z1+{oL z u+2}+{oL z u} =
         (fullCycleType z1+{oL z u})+{oL z u+2}:=by ac_rfl
     rw [h3,cg,ci] at h2
     have h4:(fullCycleType z'+{oL z u})+({oL z u+1}+{1}) =
         (fullCycleType z+{oL z u+2})+({oL z u+1}+{1}):=by
       calc (fullCycleType z'+{oL z u})+({oL z u+1}+{1})
           = fullCycleType z'+({oL z u+1}+{1})+{oL z u}:=by ac_rfl
         _=fullCycleType z+({1}+{oL z u+1})+{oL z u+2}:=h2
         _=(fullCycleType z+{oL z u+2})+({oL z u+1}+{1}):=by ac_rfl
     exact add_right_cancel h4
   have a5:z'.SameCycle (ι (x u)) (ι u) :=
     (_d z1 e (ι u)).mpr (Or.inl a4.symm)
   have bx:z'.SameCycle (ι u) a:=a5.symm.trans r
   have a0:oL z' (ι u)=oL z u+2:=by
     rw [← _b a5,_L z1 e,o,a3]
   refine ⟨bw,bx,a0,?_,?_⟩
   · intro v hv
     have h1:z1.SameCycle (ι u) (ι v) :=
       (_d z0 n (ι v)).mpr (Or.inl ((_h z 1 u v).mpr hv))
     have h2:z'.SameCycle (ι (x u)) (ι v) :=
       (_d z1 e (ι v)).mpr (Or.inl (a4.symm.trans h1))
     have a2:z'.SameCycle (ι u) (ι v):=a5.symm.trans h2
     exact ⟨a2,by rw [← _b a2,a0]⟩
   · intro v d6;have bz : ¬ z0.SameCycle (ι u) (ι v):=fun h => d6 ((_h z 1 u v).mp h);have c0 : ¬ z0.SameCycle b (ι v):=fun h => _g z 1 v 1 h.symm
     have c1 : ¬ z1.SameCycle (ι (x u)) (ι v):=fun h => by
       rcases (_d z0 n (ι v)).mp (a4.trans h) with ha | hb
       · exact bz ha
       · exact c0 hb
     have c2 : ¬ z1.SameCycle a (ι v):=fun h =>
       _g z 1 v 0
         ((_j z0 l p (y := ι v)).mp h).symm
     refine ⟨fun a2 => ?_,
       by rw [_r z1 c1 c2,_r z0 bz c0,
         show oL z0 (ι v)=oL z v from _o z 1 v],
       fun w => (_j z1 c1 c2).trans
         ((_j z0 bz c0).trans (_h z 1 v w))⟩
     rcases (_d z1 e (ι v)).mp (a5.trans a2) with ha | hb
     · exact c1 ha
     · exact c2 hb
 · intro b9;have ae : ¬ z0.SameCycle (ι u) (ι (x u)):=fun h => b9 ((_h z 1 u (x u)).mp h);have af : ¬ z0.SameCycle b (ι (x u)):=fun h => _g z 1 (x u) 1 h.symm
   have ag : ¬ z1.SameCycle (ι (x u)) (ι u):=fun h => by
     rcases (_d z0 n (ι (x u))).mp h.symm with ha | hb
     · exact ae ha
     · exact af hb
   have o:oL z1 (ι (x u))=oL z (x u):=by
     rw [_r z0 ae af,show oL z0 (ι (x u))=oL z (x u) from _o z 1 (x u)]
   have bw:fullCycleType z'+{oL z u,oL z (x u)} =
       fullCycleType z+{oL z u+1,oL z (x u)+1}:=by
     have h:=_n z1 e;rw [o,a3] at h
     have ch:({oL z (x u),1}:Multiset ℕ)={oL z (x u)}+{1}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     have ci:({1,oL z u+1}:Multiset ℕ)={1}+{oL z u+1}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     have cq:({oL z u,oL z (x u)}:Multiset ℕ)={oL z u}+{oL z (x u)}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     have d5:({oL z u+1,oL z (x u)+1}:Multiset ℕ)={oL z u+1}+{oL z (x u)+1}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     rw [ch] at h
     have h2:fullCycleType z'+({oL z (x u)}+{1})+{oL z u} =
         fullCycleType z1+{oL z (x u)+1}+{oL z u}:=congrArg (· + {oL z u}) h
     have h3:fullCycleType z1+{oL z (x u)+1}+{oL z u} =
         (fullCycleType z1+{oL z u})+{oL z (x u)+1}:=by ac_rfl
     rw [h3,cg,ci] at h2;rw [cq,d5]
     have h4:(fullCycleType z'+({oL z u}+{oL z (x u)}))+{1} =
         (fullCycleType z+({oL z u+1}+{oL z (x u)+1}))+{1}:=by
       calc (fullCycleType z'+({oL z u}+{oL z (x u)}))+{1}
           = fullCycleType z'+({oL z (x u)}+{1})+{oL z u}:=by ac_rfl
         _=fullCycleType z+({1}+{oL z u+1})+{oL z (x u)+1}:=h2
         _=(fullCycleType z+({oL z u+1}+{oL z (x u)+1}))+{1}:=by ac_rfl
     exact add_right_cancel h4
   have q : ¬ z1.SameCycle a (ι u):=fun h =>
     l ((_j z0 l p (y := ι u)).mp h).symm
   have a9 : ¬ z'.SameCycle (ι u) (ι (x u)):=fun h => by
     rcases (_d z1 e (ι u)).mp h.symm with ha | hb
     · exact ag ha
     · exact q hb
   have au : ¬ z'.SameCycle (ι u) a:=fun h => a9 (h.trans r.symm)
   have a0:oL z' (ι u)=oL z u+1:=by
     rw [_r z1 ag q,ar]
   have ai:oL z' (ι (x u))=oL z (x u)+1:=by
     rw [_L z1 e,o,a3]
   refine ⟨bw,a9,au,a0,ai,?_,?_,?_⟩
   · intro v hv
     have h1:z1.SameCycle (ι u) (ι v) :=
       (_d z0 n (ι v)).mpr (Or.inl ((_h z 1 u v).mpr hv))
     have a2:z'.SameCycle (ι u) (ι v) :=
       (_j z1 ag q).mpr h1
     exact ⟨a2,by rw [← _b a2,a0]⟩
   · intro v hv
     have h1:z1.SameCycle (ι (x u)) (ι v) :=
       (_j z0 ae af).mpr ((_h z 1 (x u) v).mpr hv)
     have a2:z'.SameCycle (ι (x u)) (ι v) :=
       (_d z1 e (ι v)).mpr (Or.inl h1)
     exact ⟨a2,by rw [← _b a2,ai]⟩
   · intro v cu cv;have bz : ¬ z0.SameCycle (ι u) (ι v):=fun h => cu ((_h z 1 u v).mp h);have c0 : ¬ z0.SameCycle b (ι v):=fun h => _g z 1 v 1 h.symm
     have c1 : ¬ z1.SameCycle (ι (x u)) (ι v):=fun h =>
       cv ((_h z 1 (x u) v).mp ((_j z0 ae af).mp h))
     have c2 : ¬ z1.SameCycle a (ι v):=fun h =>
       _g z 1 v 0
         ((_j z0 l p (y := ι v)).mp h).symm
     refine ⟨fun a2 => ?_,fun a2 => ?_,
       by rw [_r z1 c1 c2,_r z0 bz c0,
         show oL z0 (ι v)=oL z v from _o z 1 v],
       fun w => (_j z1 c1 c2).trans
         ((_j z0 bz c0).trans (_h z 1 v w))⟩
     · have h1:=(_j z1 ag q).mp a2;rcases (_d z0 n (ι v)).mp h1 with ha | hb
       · exact bz ha
       · exact c0 hb
     · rcases (_d z1 e (ι v)).mp a2 with ha | hb
       · exact c1 ha
       · exact c2 hb
private lemma _bn {d : ℕ} {x y z:Perm (Fin d)}
   (aa:x * y * z=1) (b5:Transitive x y z)
   (u:Fin d) (b6:x u≠ u) (n : ¬ z.SameCycle u (x u)) (t : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+2 * t))) (ι : Fin d ↪ Fin (d+2 * t))
     (f_map:Fin d→ Fin (d+2 * t)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate t 2 ∧
     fullCycleType y'=fullCycleType y+Multiset.replicate t 2 ∧
     fullCycleType z'+{oL z u,oL z (x u)}=fullCycleType z+{oL z u+t,oL z (x u)+t} ∧
     ¬ z'.SameCycle (ι u) (ι (x u)) ∧
     oL z' (ι u)=oL z u+t∧oL z' (ι (x u))=oL z (x u)+t ∧
     (∀ v:Fin d,oL y' (ι v)=oL y v ∧
       (∀ w:Fin d,y'.SameCycle (ι v) (ι w)↔y.SameCycle v w)) ∧
     (∀ v:Fin d,x.SameCycle u v →
       oL x' (f_map v)=oL x u∧x'.SameCycle (f_map u) (f_map v)∧z'.SameCycle (ι v) (f_map v)) ∧
     (∀ v:Fin d,¬ x.SameCycle u v→ x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ w:Fin d,w≠ u→ z'.SameCycle (ι (x w)) (x' (ι w))∧(x w≠ w→ x' (ι w)≠ ι w)) ∧
     (∀ v:Fin d,z.SameCycle u v→ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z u+t) ∧
     (∀ v:Fin d,z.SameCycle (x u) v→ z'.SameCycle (ι (x u)) (ι v)∧oL z' (ι v)=oL z (x u)+t) ∧
     (∀ v:Fin d,¬ z.SameCycle u v→ ¬ z.SameCycle (x u) v →
       ¬ z'.SameCycle (ι u) (ι v) ∧ ¬ z'.SameCycle (ι (x u)) (ι v) ∧
       oL z' (ι v)=oL z v∧(∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 cases t with
 | zero =>
   refine ⟨x,y,z,Function.Embedding.refl _,id,aa,b5,by simp,by simp,by simp,
     n,by simp,by simp,
     fun v => ⟨rfl,fun _ => Iff.rfl⟩,
     fun v hv => ⟨(_b hv).symm,hv,SameCycle.refl _ _⟩,
     fun v _ => ⟨rfl,rfl,fun _ => Iff.rfl⟩,
     fun w _ => ⟨SameCycle.refl _ _,id⟩,
     fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun v h1 h2 => ⟨h1,h2,rfl,fun _ => Iff.rfl⟩⟩
 | succ t' =>
   rcases _bi aa b5 u b6 with
     ⟨x1,y1,z1,ι1,a,b,ag,ay,az,b0,p,hx1a,_,hx1b,
       hns1_uv,hns1_ub,hb_ne,hx1_val,hx1_fmap,hx1_diff,hy1_all,hz1_ub,hz1_xua,_,hz1_diff⟩
   rcases hz1_diff n with ⟨b1,ah,o,m,a1,
     hz1_u,hz1_xu,hz1_other⟩
   have s:x1 (ι1 u)≠ ι1 u:=by
     rw [p];intro h;exact o (h ▸ SameCycle.refl _ _)
   have j : ¬ z1.SameCycle (ι1 u) (x1 (ι1 u)):=by rw [p];exact o
   rcases _ag ag ay (ι1 u) s j t' with
     ⟨x2,y2,z2,ι2,_,ai,b2,b3,b4,aj,a2,a7,a8,
       hy2_all,_,hx2_diff,hz2_u,hz2_a,hz2_other⟩
   have ab:d+2+2 * t'=d+2 * (t'+1):=by omega
   rcases _z ab ai b2 with
     ⟨a9,ak,al,am,an,r,g,i⟩
   set e:=finCongr ab;set x':=e.permCongr x2;set y':=e.permCongr y2;set z':=e.permCongr z2;let ι : Fin d ↪ Fin (d+2 * (t'+1)):=(ι1.trans ι2).trans e.toEmbedding;have hι_eq : ∀ v:Fin d,ι v=e (ι2 (ι1 v)):=fun _ => rfl;let f_map:Fin d→ Fin (d+2 * (t'+1)):=fun v => e (ι2 (if v=u then b else ι1 v))
   have ao:fullCycleType x'=fullCycleType x+Multiset.replicate (t'+1) 2:=by
     rw [al,b3,az,replicate_succ,← _a];ac_rfl
   have ap:fullCycleType y'=fullCycleType y+Multiset.replicate (t'+1) 2:=by
     rw [am,b4,b0,replicate_succ,← _a];ac_rfl
   have l:oL z1 (x1 (ι1 u))=oL z (x u)+1:=by
     rw [p,← _b hz1_xua,a1]
   have aq:fullCycleType z'+{oL z u,oL z (x u)} =
       fullCycleType z+{oL z u+(t'+1),oL z (x u)+(t'+1)}:=by
     rw [an];rw [m,l] at aj
     have h1:fullCycleType z2+{oL z u+1,oL z (x u)+1}+{oL z u,oL z (x u)} =
         fullCycleType z1+{oL z u+1+t',oL z (x u)+1+t'}+{oL z u,oL z (x u)} :=
       congrArg (· + {oL z u,oL z (x u)}) aj
     have h2:fullCycleType z1+{oL z u+1+t',oL z (x u)+1+t'}+{oL z u,oL z (x u)} =
         (fullCycleType z1+{oL z u,oL z (x u)})+{oL z u+(t'+1),oL z (x u)+(t'+1)}:=by
       rw [show oL z u+1+t'=oL z u+(t'+1) by omega,
         show oL z (x u)+1+t'=oL z (x u)+(t'+1) by omega];ac_rfl
     rw [h2,b1] at h1
     have h3:(fullCycleType z2+{oL z u,oL z (x u)})+{oL z u+1,oL z (x u)+1} =
         (fullCycleType z+{oL z u+(t'+1),oL z (x u)+(t'+1)})+{oL z u+1,oL z (x u)+1}:=by
       calc (fullCycleType z2+{oL z u,oL z (x u)})+{oL z u+1,oL z (x u)+1}
           = fullCycleType z2+{oL z u+1,oL z (x u)+1}+{oL z u,oL z (x u)}:=by ac_rfl
         _=fullCycleType z+{oL z u+1,oL z (x u)+1} +
               {oL z u+(t'+1),oL z (x u)+(t'+1)}:=h1
         _=(fullCycleType z+{oL z u+(t'+1),oL z (x u)+(t'+1)}) +
               {oL z u+1,oL z (x u)+1}:=by ac_rfl
     exact add_right_cancel h3
   have f:z2.SameCycle (ι2 (x1 (ι1 u))) (ι2 (ι1 (x u))) :=
     (hz2_a (ι1 (x u)) (by rw [p];exact hz1_xua.symm)).1
   have q : ¬ z'.SameCycle (ι u) (ι (x u)):=fun h => by
     have h2:=(g (ι2 (ι1 u)) (ι2 (ι1 (x u)))).2.2.mp h;exact a2 (h2.trans f.symm)
   have a3:oL z' (ι u)=oL z u+(t'+1):=by
     rw [hι_eq,(i _).2.2,a7,m];omega
   have a0:oL z' (ι (x u))=oL z (x u)+(t'+1):=by
     rw [hι_eq,(i _).2.2,← _b f,a8,l];omega
   have k : ∀ v1 v2:Fin (d+2),z1.SameCycle v1 v2→ z2.SameCycle (ι2 v1) (ι2 v2):=by
     intro v1 v2 hv
     by_cases h1:z1.SameCycle (ι1 u) v1
     · exact (hz2_u v1 h1).1.symm.trans (hz2_u v2 (h1.trans hv)).1
     · by_cases h2:z1.SameCycle (x1 (ι1 u)) v1
       · exact (hz2_a v1 h2).1.symm.trans (hz2_a v2 (h2.trans hv)).1
       · exact ((hz2_other v1 h1 h2).2.2.2 v2).mpr hv
   refine ⟨x',y',z',ι,f_map,a9,ak,ao,ap,aq,
     q,a3,a0,?_,?_,?_,?_,?_,?_,?_⟩
   · intro v
     exact ⟨by rw [hι_eq,(i _).2.1,(hy2_all _).1,(hy1_all v).1],
       fun w => (g _ _).2.1.trans (((hy2_all _).2 _).trans ((hy1_all v).2 w))⟩
   · intro v b9;have ac:=hx1_fmap v b9;dsimp only at ac;have ar:=hx1_fmap u (SameCycle.refl _ _);dsimp only at ar;simp only [ite_true] at ar;have a4 : ¬ x1.SameCycle (ι1 u) (if v=u then b else ι1 v):=ac.2.2.2;have b7:=hx2_diff _ a4;have b8:=hx2_diff b hns1_ub;have as:x1.SameCycle b (if v=u then b else ι1 v):=ar.2.1.symm.trans ac.2.1
     refine ⟨by rw [(i _).1,b7.2.1,ac.1],
       (g _ _).1.mpr (by
         simp only [ite_true]
         exact (b8.2.2 _).mpr as),
       (g _ _).2.2.mpr (k _ _ ac.2.2.1)⟩
   · intro v af;have h1:=hx1_diff v af;have ad:v≠ u:=fun h => af (h ▸ SameCycle.refl _ _);have h2:=hx2_diff (ι1 v) (hns1_uv v ad)
     refine ⟨by rw [hι_eq,hι_eq,(r _).1,h2.1,h1.1],
       by rw [hι_eq,(i _).1,h2.2.1,h1.2.1],
       fun w => (g _ _).1.trans ((h2.2.2 _).trans (h1.2.2 w))⟩
   · intro w av;have h2:=hx2_diff (ι1 w) (hns1_uv w av)
     have au:x' (ι w)=e (ι2 (x1 (ι1 w))):=by rw [hι_eq,(r _).1,h2.1]
     rw [au]
     by_cases a6:x w=u
     · have a5:=(hx1_val w av).2 a6;rw [a5]
       refine ⟨(g _ _).2.2.mpr (k _ _ (by rw [a6];exact hz1_ub)),
         fun _ h => hb_ne w (ι2.injective (e.injective h))⟩
     · have a5:=(hx1_val w av).1 a6;rw [a5];refine ⟨SameCycle.refl _ _,fun hxw h => hxw (ι.injective h)⟩
   · intro v hv;have h1:=hz1_u v hv;have h2:=hz2_u (ι1 v) h1.1
     exact ⟨(g _ _).2.2.mpr h2.1,
       by rw [hι_eq,(i _).2.2,h2.2,m];omega⟩
   · intro v hv;have h1:=hz1_xu v hv
     have h2:=hz2_a (ι1 v) (by rw [p];exact hz1_xua.symm.trans h1.1)
     exact ⟨(g _ _).2.2.mpr (f.symm.trans h2.1),
       by rw [hι_eq,(i _).2.2,h2.2,l];omega⟩
   · intro v aw ax;have h1:=hz1_other v aw ax
     have ae : ¬ z1.SameCycle (x1 (ι1 u)) (ι1 v):=by
       rw [p];exact fun h => h1.2.1 (hz1_xua.trans h)
     have h2:=hz2_other (ι1 v) h1.1 ae
     refine ⟨fun h => h2.1 ((g _ _).2.2.mp h),
       fun h => h2.2.1 (f.trans ((g _ _).2.2.mp h)),
       by rw [hι_eq,(i _).2.2,h2.2.2.1,h1.2.2.1],
       fun w => (g _ _).2.2.trans ((h2.2.2.2 _).trans (h1.2.2.2 w))⟩
private lemma _bo {d : ℕ} {x y z:Perm (Fin d)}
   (a2:x * y * z=1) (aw:Transitive x y z)
   (u:Fin d) (ax:x u≠ u) (n:z.SameCycle u (x u)) (t : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+2 * t))) (ι : Fin d ↪ Fin (d+2 * t))
     (f_map:Fin d→ Fin (d+2 * t)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate t 2 ∧
     fullCycleType y'=fullCycleType y+Multiset.replicate t 2 ∧
     fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+2 * t} ∧
     oL z' (ι u)=oL z u+2 * t ∧
     (∀ v:Fin d,oL y' (ι v)=oL y v ∧
       (∀ w:Fin d,y'.SameCycle (ι v) (ι w)↔y.SameCycle v w)) ∧
     (∀ v:Fin d,x.SameCycle u v →
       oL x' (f_map v)=oL x u∧x'.SameCycle (f_map u) (f_map v)∧z'.SameCycle (ι v) (f_map v)) ∧
     (∀ v:Fin d,¬ x.SameCycle u v→ x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ w:Fin d,w≠ u→ z'.SameCycle (ι (x w)) (x' (ι w))∧(x w≠ w→ x' (ι w)≠ ι w)) ∧
     (∀ v:Fin d,z.SameCycle u v→ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z u+2 * t) ∧
     (∀ v:Fin d,¬ z.SameCycle u v→ ¬ z'.SameCycle (ι u) (ι v)∧oL z' (ι v)=oL z v ∧
       (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 cases t with
 | zero =>
   refine ⟨x,y,z,Function.Embedding.refl _,id,a2,aw,by simp,by simp,by simp,
     by simp,
     fun v => ⟨rfl,fun _ => Iff.rfl⟩,
     fun v hv => ⟨(_b hv).symm,hv,SameCycle.refl _ _⟩,
     fun v _ => ⟨rfl,rfl,fun _ => Iff.rfl⟩,
     fun w _ => ⟨SameCycle.refl _ _,id⟩,
     fun v hv => ⟨hv,by simp [_b hv]⟩,
     fun v hv => ⟨hv,rfl,fun _ => Iff.rfl⟩⟩
 | succ t' =>
   rcases _bi a2 aw u ax with
     ⟨x1,y1,z1,ι1,a,b,a7,an,ao,ap,aq,hx1a,a8,hx1b,
       hns1_uv,hns1_ub,hb_ne,hx1_val,hx1_fmap,hx1_diff,hy1_all,hz1_ub,hz1_xua,hz1_same,_⟩
   rcases hz1_same n with ⟨ar,s,k,a9,l⟩
   have o:x1 (ι1 u)≠ ι1 u:=fun h => by
     have:=(_x x1 (ι1 u)).mpr h;omega
   have i:z1.SameCycle (ι1 u) (x1 (ι1 u)):=by rw [aq];exact s
   rcases _ah a7 an (ι1 u) o i t' with
     ⟨x2,y2,z2,ι2,_,aa,as,au,av,ab,a0,
       hy2_all,_,hx2_diff,hz2_u,hz2_other⟩
   have a3:d+2+2 * t'=d+2 * (t'+1):=by omega
   rcases _z a3 aa as with
     ⟨a1,ac,ad,ae,af,m,f,g⟩
   set e:=finCongr a3;set x':=e.permCongr x2;set y':=e.permCongr y2;set z':=e.permCongr z2;let ι : Fin d ↪ Fin (d+2 * (t'+1)):=(ι1.trans ι2).trans e.toEmbedding;have hι_eq : ∀ v:Fin d,ι v=e (ι2 (ι1 v)):=fun _ => rfl;let f_map:Fin d→ Fin (d+2 * (t'+1)):=fun v => e (ι2 (if v=u then b else ι1 v))
   have ag:fullCycleType x'=fullCycleType x+Multiset.replicate (t'+1) 2:=by
     rw [ad,au,ao,replicate_succ,← _a];ac_rfl
   have ah:fullCycleType y'=fullCycleType y+Multiset.replicate (t'+1) 2:=by
     rw [ae,av,ap,replicate_succ,← _a];ac_rfl
   have ai:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+2 * (t'+1)}:=by
     rw [af];rw [k] at ab
     have h1:fullCycleType z2+{oL z u+2}+{oL z u} =
         fullCycleType z1+{oL z u+2+2 * t'}+{oL z u}:=congrArg (· + {oL z u}) ab
     have h2:fullCycleType z1+{oL z u+2+2 * t'}+{oL z u} =
         (fullCycleType z1+{oL z u})+{oL z u+2 * (t'+1)}:=by
       rw [show oL z u+2+2 * t'=oL z u+2 * (t'+1) by omega];ac_rfl
     rw [h2,ar] at h1
     have h3:(fullCycleType z2+{oL z u})+{oL z u+2} =
         (fullCycleType z+{oL z u+2 * (t'+1)})+{oL z u+2}:=by
       calc (fullCycleType z2+{oL z u})+{oL z u+2}
           = fullCycleType z2+{oL z u+2}+{oL z u}:=by ac_rfl
         _=fullCycleType z+{oL z u+2}+{oL z u+2 * (t'+1)}:=h1
         _=(fullCycleType z+{oL z u+2 * (t'+1)})+{oL z u+2}:=by ac_rfl
     exact add_right_cancel h3
   have p:oL z' (ι u)=oL z u+2 * (t'+1):=by
     rw [hι_eq,(g _).2.2,a0,k];omega
   have j : ∀ v1 v2:Fin (d+2),z1.SameCycle v1 v2→ z2.SameCycle (ι2 v1) (ι2 v2):=by
     intro v1 v2 hv
     by_cases h1:z1.SameCycle (ι1 u) v1
     · exact (hz2_u v1 h1).1.symm.trans (hz2_u v2 (h1.trans hv)).1
     · exact ((hz2_other v1 h1).2.2 v2).mpr hv
   refine ⟨x',y',z',ι,f_map,a1,ac,ag,ah,ai,p,
     ?_,?_,?_,?_,?_,?_⟩
   · intro v
     exact ⟨by rw [hι_eq,(g _).2.1,(hy2_all _).1,(hy1_all v).1],
       fun w => (f _ _).2.1.trans (((hy2_all _).2 _).trans ((hy1_all v).2 w))⟩
   · intro v b0;have a4:=hx1_fmap v b0;dsimp only at a4;have aj:=hx1_fmap u (SameCycle.refl _ _);dsimp only at aj;simp only [ite_true] at aj;have ay:=hx2_diff _ a4.2.2.2;have az:=hx2_diff b hns1_ub;have ak:x1.SameCycle b (if v=u then b else ι1 v):=aj.2.1.symm.trans a4.2.1
     refine ⟨by rw [(g _).1,ay.2.1,a4.1],
       (f _ _).1.mpr (by simp only [ite_true];exact (az.2.2 _).mpr ak),
       (f _ _).2.2.mpr (j _ _ a4.2.2.1)⟩
   · intro v a6;have h1:=hx1_diff v a6;have a5:v≠ u:=fun h => a6 (h ▸ SameCycle.refl _ _);have h2:=hx2_diff (ι1 v) (hns1_uv v a5)
     refine ⟨by rw [hι_eq,hι_eq,(m _).1,h2.1,h1.1],
       by rw [hι_eq,(g _).1,h2.2.1,h1.2.1],
       fun w => (f _ _).1.trans ((h2.2.2 _).trans (h1.2.2 w))⟩
   · intro w am;have h2:=hx2_diff (ι1 w) (hns1_uv w am)
     have al:x' (ι w)=e (ι2 (x1 (ι1 w))):=by rw [hι_eq,(m _).1,h2.1]
     rw [al]
     by_cases r:x w=u
     · have q:=(hx1_val w am).2 r;rw [q]
       refine ⟨(f _ _).2.2.mpr (j _ _ (by rw [r];exact hz1_ub)),
         fun _ h => hb_ne w (ι2.injective (e.injective h))⟩
     · have q:=(hx1_val w am).1 r;rw [q];refine ⟨SameCycle.refl _ _,fun hxw h => hxw (ι.injective h)⟩
   · intro v hv;have h1:=a9 v hv;have h2:=hz2_u (ι1 v) h1.1
     exact ⟨(f _ _).2.2.mpr h2.1,
       by rw [hι_eq,(g _).2.2,h2.2,k];omega⟩
   · intro v b1;have h1:=l v b1;have h2:=hz2_other (ι1 v) h1.1
     refine ⟨fun h => h2.1 ((f _ _).2.2.mp h),
       by rw [hι_eq,(g _).2.2,h2.2.1,h1.2.1],
       fun w => (f _ _).2.2.trans ((h2.2.2 _).trans (h1.2.2 w))⟩
private lemma _aT {d : ℕ} {p:Perm (Fin d)}
   {u v:Fin d} (k : ¬ p.SameCycle u v) (i:oL p u+oL p v=d) :
   fullCycleType p={oL p u,oL p v}:=by
 classical
 have g:Disjoint (_J p u) (_J p v):=_aI k
 have h:_J p u ∪ _J p v=Finset.univ :=
   Finset.eq_univ_of_card _ (by
     rw [Finset.card_union_of_disjoint g,Fintype.card_fin]
     exact i)
 have a : ∀ w:Fin d,p.SameCycle u w∨p.SameCycle v w:=fun w => by
   have hm:w ∈ _J p u ∪ _J p v:=by rw [h];exact mem_univ w
   rcases mem_union.mp hm with h1 | h2
   · exact Or.inl (_y.mp h1)
   · exact Or.inr (_y.mp h2)
 have l:0 < oL p u:=_aF p u;have n:0 < oL p v:=_aF p v
 ext m
 by_cases j:m=0
 · subst j
   rw [_ab,insert_eq_cons,count_cons,
     count_singleton,if_neg (Nat.ne_of_gt l).symm,if_neg (Nat.ne_of_gt n).symm]
 · have f:0 < m:=Nat.pos_of_ne_zero j;apply Nat.eq_of_mul_eq_mul_left f;rw [_Q]
   by_cases e:m=oL p u
   · by_cases b:m=oL p v
     · have hf:Finset.univ.filter (fun w:Fin d => oL p w=m)=Finset.univ:=by
         ext w;simp only [mem_filter,mem_univ,true_and,iff_true]
         rcases a w with h1 | h2
         · rw [← _b h1,e]
         · rw [← _b h2,b]
       rw [hf,card_univ,Fintype.card_fin,insert_eq_cons,count_cons,
         count_singleton,if_pos e,if_pos b]
       omega
     · have hf:Finset.univ.filter (fun w:Fin d => oL p w=m)=_J p u:=by
         ext w;simp only [mem_filter,mem_univ,true_and,_y]
         constructor
         · intro ho;rcases a w with h1 | h2
           · exact h1
           · exfalso;apply b;rw [← ho,← _b h2]
         · intro h1;rw [← _b h1,e]
       rw [hf,insert_eq_cons,count_cons,count_singleton,
         if_pos e,if_neg b]
       change oL p u=m * (0+1);omega
   · by_cases b:m=oL p v
     · have hf:Finset.univ.filter (fun w:Fin d => oL p w=m)=_J p v:=by
         ext w;simp only [mem_filter,mem_univ,true_and,_y]
         constructor
         · intro ho;rcases a w with h1 | h2
           · exfalso;apply e;rw [← ho,← _b h1]
           · exact h2
         · intro h2;rw [← _b h2,b]
       rw [hf,insert_eq_cons,count_cons,count_singleton,
         if_neg e,if_pos b]
       change oL p v=m * (1+0);omega
     · have hf:Finset.univ.filter (fun w:Fin d => oL p w=m) = ∅ := by
         ext w;simp only [mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
         intro ho;rcases a w with h1 | h2
         · exact e (by rw [← ho,← _b h1])
         · exact b (by rw [← ho,← _b h2])
       rw [hf,Finset.card_empty,insert_eq_cons,count_cons,
         count_singleton,if_neg e,if_neg b]
       simp
private def _H (n : ℕ) (hn:0 < n):Perm (Fin n) where
 toFun i:=⟨(i.val+1) % n,Nat.mod_lt _ hn⟩
 invFun i:=⟨(i.val+n - 1) % n,Nat.mod_lt _ hn⟩
 left_inv i:=by
   ext
   dsimp only
   by_cases h:i.val+1 < n
   · rw [Nat.mod_eq_of_lt h,show i.val+1+n - 1=i.val+n by omega,
       Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
   · have hi:i.val+1=n:=by omega
     rw [hi,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega)]
     omega
 right_inv i:=by
   ext
   dsimp only
   rw [Nat.mod_add_mod,show i.val+n - 1+1=i.val+n by omega,
     Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
private lemma _ad (n : ℕ) (hn:0 < n) (k : ℕ) (i:Fin n) :
   ((_H n hn ^ k) i).val=(i.val+k) % n:=by
 induction k with
 | zero => simp [Nat.mod_eq_of_lt i.isLt]
 | succ k ih =>
   rw [pow_succ',Perm.mul_apply];change (((_H n hn ^ k) i).val+1) % n=(i.val+(k+1)) % n;rw [ih,Nat.mod_add_mod,add_assoc]
private lemma _bh (n : ℕ) (hn:0 < n) (u:Fin n) :
   oL (_H n hn) u=n:=by
 rcases _A (_H n hn) u with ⟨e,f,_,_⟩
 have h1:(_H n hn ^ n) u=u:=by
   ext;rw [_ad,Nat.add_mod_right,Nat.mod_eq_of_lt u.isLt]
 have hle:oL (_H n hn) u≤ n:=Nat.le_of_dvd hn (f n h1);have hpos:0 < oL (_H n hn) u:=_aF _ _
 by_contra hne
 have hlt:oL (_H n hn) u < n:=by omega
 have a:=congrArg Fin.val e;rw [_ad] at a
 by_cases d:u.val+oL (_H n hn) u < n
 · rw [Nat.mod_eq_of_lt d] at a;omega
 · have b:(u.val+oL (_H n hn) u) % n=u.val+oL (_H n hn) u - n:=by
     have:=Nat.mod_eq_sub_mod (by omega:n≤ u.val+oL (_H n hn) u)
     rw [this,Nat.mod_eq_of_lt (by omega)]
   rw [b] at a;omega
private lemma _ax {d : ℕ} (hd:0 < d) {x y:Perm (Fin d)}
   (a:x * y * _H d hd=1):Transitive x y (_H d hd):=by
 rw [_B a];intro i j;let z:=_H d hd
 have hz:z ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))):=subset_closure (by simp)
 refine ⟨z ^ ((j.val+d - i.val) % d),pow_mem _ hz _,?_⟩
 ext
 rw [_ad,Nat.add_mod_mod]
 by_cases hij:i.val≤ j.val
 · rw [show i.val+(j.val+d - i.val)=j.val+d by omega,Nat.add_mod_right,
     Nat.mod_eq_of_lt j.isLt]
 · rw [show i.val+(j.val+d - i.val)=j.val+d by omega,Nat.add_mod_right,
     Nat.mod_eq_of_lt j.isLt]
private lemma _bN {d : ℕ} {x y z:Perm (Fin d)}
   (a1:x * y * z=1) (a7:Transitive x y z) (q:Fin d) :
   let u:=z q;let t:=swap u.succ (0:Fin (d+1));let x':=_u x;let y':=_u y * t;let z':=t * _u z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z q}=fullCycleType z+{oL z q+1} ∧
   (∀ v:Fin d,x' v.succ=(x v).succ∧oL x' v.succ=oL x v) ∧
   (∀ v:Fin d,v≠ q→ z' v.succ=(z v).succ):=by
 intro u t x' y' z';rcases _cr a1 a7 u with ⟨l,r,_,w,a0,_,_,_,_⟩;set x1:=t * _u x * t;set y1:=t * _u y;set z1:=_u z * t
 have f:t⁻¹ = t:=by simp [t]
 have a2:t * t=1:=swap_mul_self _ _
 have a8:t * x1 * t⁻¹ = x':=by
   rw [f]
   calc t * (t * _u x * t) * t=(t * t) * _u x * (t * t):=by simp only [mul_assoc]
     _=x':=by rw [a2,one_mul,mul_one]
 have a3:t * y1 * t⁻¹ = y':=by
   rw [f]
   calc t * (t * _u y) * t=(t * t) * _u y * t:=by simp only [mul_assoc]
     _=y':=by rw [a2,one_mul]
 have a4:t * z1 * t⁻¹ = z':=by
   rw [f]
   calc t * (_u z * t) * t=t * _u z * (t * t):=by simp only [mul_assoc]
     _=z':=by rw [a2,mul_one]
 have e:x1 * y1 * z1=1:=l
 have m:x' * y' * z'=1:=by
   rw [← a8,← a3,← a4]
   calc (t * x1 * t⁻¹) * (t * y1 * t⁻¹) * (t * z1 * t⁻¹)
       = t * (x1 * y1 * z1) * t⁻¹ := by group
     _=1:=by rw [e,mul_one,mul_inv_cancel]
 have a5:Transitive x' y' z':=by
   rw [_B m];have a6:=(_B e).mp r;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d+1))))
   have n : ∀ g ∈ Subgroup.closure ({y1,z1}:Set (Perm (Fin (d+1)))),
       t * g * t⁻¹ ∈ G:=by
     intro g hg
     induction hg using closure_induction with
     | mem s hs =>
       rcases hs with rfl | rfl
       · rw [a3];exact subset_closure (by simp)
       · rw [a4];exact subset_closure (by simp)
     | one => simp [G.one_mem]
     | mul a b _ _ iha ihb =>
       have h:t * (a * b) * t⁻¹ = (t * a * t⁻¹) * (t * b * t⁻¹):=by group
       rw [h];exact G.mul_mem iha ihb
     | inv a _ iha =>
       have h:t * a⁻¹ * t⁻¹ = (t * a * t⁻¹)⁻¹ := by group
       rw [h];exact G.inv_mem iha
   intro i j;rcases a6 (t⁻¹ i) (t⁻¹ j) with ⟨g,hg,a9⟩;refine ⟨t * g * t⁻¹,n g hg,?_⟩;change t (g (t⁻¹ i))=j;rw [a9,_p]
 have k:oL z u=oL z q:=(_b ⟨1,by simp [u]⟩).symm
 refine ⟨m,a5,_O x,
   by rw [← a3,_ak];exact w,
   by rw [← a4,_ak,← k];exact a0,
   fun v => ⟨_K x v,_C x v⟩,
   fun v hv => ?_⟩
 have o:z v≠ u:=fun h => hv (z.injective h);have p:(z v).succ≠ u.succ:=fun h => o (Fin.succ_injective _ h);change t (_u z v.succ)=(z v).succ;rw [_K,swap_apply_of_ne_of_ne p (Fin.succ_ne_zero _)]
private lemma _ao {d : ℕ} {x y z:Perm (Fin d)}
   (a3:x * y * z=1) (aa:Transitive x y z)
   (ab:fullCycleType y={d}) (ac:fullCycleType z={d})
   (p_one self_dart:Fin d) (dist0 self_step : ℕ)
   (f:self_step≤ dist0) (q:dist0 < d)
   (ad:p_one≠ self_dart) (n:x self_dart≠ self_dart)
   (g:x self_dart=(z ^ self_step) self_dart)
   (i:x p_one=(z ^ dist0) self_dart) (s : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+s))) (p_one' self_dart':Fin (d+s)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate s 1 ∧
     fullCycleType y'={d+s} ∧
     fullCycleType z'={d+s} ∧
     oL x' p_one'=oL x p_one ∧
     p_one'≠ self_dart' ∧
     x' self_dart'≠ self_dart' ∧
     x' self_dart'=(z' ^ self_step) self_dart' ∧
     x' p_one'=(z' ^ dist0) self_dart':=by
 induction s with
 | zero =>
   exact ⟨x,y,z,p_one,self_dart,a3,aa,by simp,ab,ac,rfl,
     ad,n,g,i⟩
 | succ s ih =>
   rcases ih with ⟨xs,ys,zs,ps,ss,v,a7,a8,w,o,a0,
     hnes,hxselfs,hx_steps,hx_dists⟩
   rcases _bN v a7 (xs ps) with
     ⟨p,a1,a2,l,m,k,a9⟩
   set x':=_u xs;set y':=_u ys * swap (zs (xs ps)).succ (0:Fin (d+s+1));set z':=swap (zs (xs ps)).succ (0:Fin (d+s+1)) * _u zs
   have a4:fullCycleType x'=fullCycleType x+Multiset.replicate (s+1) 1:=by
     rw [a2,a8,replicate_succ,← _a];ac_rfl
   have a5:fullCycleType y'={d+(s+1)}:=by
     have r:oL ys (zs (xs ps))=d+s:=_f w _;rw [r,w] at l
     have h2:fullCycleType y'+{d+s}={d+(s+1)}+{d+s}:=by
       rw [show d+(s+1)=d+s+1 by omega];simpa [add_comm] using l
     exact add_right_cancel h2
   have a6:fullCycleType z'={d+(s+1)}:=by
     have t:oL zs (xs ps)=d+s:=_f o _;rw [t,o] at m
     have h2:fullCycleType z'+{d+s}={d+(s+1)}+{d+s}:=by
       rw [show d+(s+1)=d+s+1 by omega];simpa [add_comm] using m
     exact add_right_cancel h2
   have e:oL zs ss=d+s:=_f o ss;have a:=(_A zs ss).2.2.1;rw [e] at a
   have b : ∀ j : ℕ,j≤ dist0→ (z' ^ j) ss.succ=((zs ^ j) ss).succ:=by
     intro j;induction j with
     | zero => intro _;rfl
     | succ j ihj =>
       intro hle
       rw [pow_succ',Perm.mul_apply,ihj (by omega)]
       have u:(zs ^ j) ss≠ xs ps:=by
         rw [hx_dists];intro ae
         have:=a j dist0 (by omega) (by omega) ae
         omega
       rw [a9 _ u]
       congr 1;rw [pow_succ',Perm.mul_apply]
   refine ⟨x',y',z',ps.succ,ss.succ,p,a1,a4,a5,a6,
     by rw [(k ps).2,a0],fun h => hnes (Fin.succ_injective _ h),
     by rw [(k ss).1];exact fun h => hxselfs (Fin.succ_injective _ h),
     by rw [(k ss).1,hx_steps,b self_step f],
     by rw [(k ps).1,hx_dists,b dist0 (le_refl _)]⟩
private lemma _aB {d : ℕ} {x y z:Perm (Fin d)}
   (ab:x * y * z=1) (ao:Transitive x y z)
   (ap:fullCycleType y={d}) (aq:fullCycleType z={d})
   (p_one self_dart:Fin d) (dist0 self_step : ℕ)
   (i:self_step≤ dist0) (s:dist0 < d)
   (ar:p_one≠ self_dart) (p:x self_dart≠ self_dart)
   (l:x self_dart=(z ^ self_step) self_dart)
   (n:x p_one=(z ^ dist0) self_dart) (m : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+4 * m))) (p_one' self_dart':Fin (d+4 * m)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate (2 * m) 2 ∧
     fullCycleType y'={d+4 * m} ∧
     fullCycleType z'={d+4 * m} ∧
     oL x' p_one'=oL x p_one ∧
     p_one'≠ self_dart' ∧
     x' self_dart'≠ self_dart' ∧
     x' self_dart'=(z' ^ self_step) self_dart' ∧
     x' p_one'=(z' ^ dist0) self_dart':=by
 induction m with
 | zero =>
   exact ⟨x,y,z,p_one,self_dart,ab,ao,by simp,ap,aq,rfl,
     ar,p,l,n⟩
 | succ m ih =>
   rcases ih with ⟨xm,ym,zm,pm,sm,a0,aj,ak,a1,q,a2,
     hnem,hxselfm,hx_stepm,hx_distm⟩
   rcases _bb with ⟨x4,y4,z4,a3,al,am,a4,a5,_,_,_⟩;let i1:Fin (d+4 * m+4):=finSumFinEquiv (Sum.inl (xm pm));let i2:Fin (d+4 * m+4):=finSumFinEquiv (Sum.inr (0:Fin 4));let j1:Fin (d+4 * m+4):=finSumFinEquiv (Sum.inl (zm (xm pm)));let j2:Fin (d+4 * m+4):=finSumFinEquiv (Sum.inr (z4 0));have an:=_b8 a0 a3 aj al (xm pm) (0:Fin 4);set x1:=_e xm x4;set y1:=_e ym y4 * swap j1 j2;set z1:=_e zm z4 * swap i1 i2
   have ac:fullCycleType x1=fullCycleType x+Multiset.replicate (2 * (m+1)) 2:=by
     rw [_k,ak,am,
       show 2 * (m+1)=(2 * m+1)+1 by omega,replicate_succ,replicate_succ,
       insert_eq_cons,← _a,← _a,
       ← _a];ac_rfl
   have ad : ¬ (_e ym y4).SameCycle j1 j2:=_g ym y4 _ _;have ae : ¬ (_e zm z4).SameCycle i1 i2:=_g zm z4 _ _
   have af:fullCycleType y1={d+4 * (m+1)}:=by
     have h:=_n (_e ym y4) ad
     rw [_k,a1,a4,_o,_G,
       _f a1 _,_f a4 _] at h
     have h1:fullCycleType y1+({d+4 * m}+{4}) =
         {d+4 * (m+1)}+({d+4 * m}+{4}):=by
       rw [show d+4 * (m+1)=d+4 * m+4 by omega]
       have hp:({d+4 * m,4}:Multiset ℕ)={d+4 * m}+{4}:=rfl;rw [hp] at h;simpa [y1,add_assoc,add_comm,add_left_comm] using h
     exact add_right_cancel h1
   have ag:fullCycleType z1={d+4 * (m+1)}:=by
     have h:=_n (_e zm z4) ae
     rw [_k,q,a5,_o,_G,
       _f q _,_f a5 _] at h
     have h1:fullCycleType z1+({d+4 * m}+{4}) =
         {d+4 * (m+1)}+({d+4 * m}+{4}):=by
       rw [show d+4 * (m+1)=d+4 * m+4 by omega]
       have hp:({d+4 * m,4}:Multiset ℕ)={d+4 * m}+{4}:=rfl;rw [hp] at h;simpa [z1,add_assoc,add_comm,add_left_comm] using h
     exact add_right_cancel h1
   have t:d+4 * m+4=d+4 * (m+1):=by omega
   rcases _z t an.1 an.2 with
     ⟨r,a6,a7,a8,a9,k,_,aa⟩
   set e:=finCongr t;set x':=e.permCongr x1;set y':=e.permCongr y1;set z':=e.permCongr z1;let o:Fin (d+4 * m)→ Fin (d+4 * (m+1)):=fun v => e (finSumFinEquiv (Sum.inl v));have g:oL zm sm=d+4 * m:=_f q sm;have b:=(_A zm sm).2.2.1;rw [g] at b
   have f : ∀ j : ℕ,j≤ dist0→ (z' ^ j) (o sm)=o ((zm ^ j) sm):=by
     intro j;induction j with
     | zero => intro _;rfl
     | succ j ihj =>
       intro hle
       rw [pow_succ',Perm.mul_apply,ihj (by omega)]
       have u:(zm ^ j) sm≠ xm pm:=by
         rw [hx_distm];intro as
         have:=b j dist0 (by omega) (by omega) as
         omega
       have ah:finSumFinEquiv (Sum.inl ((zm ^ j) sm))≠ i1:=fun h =>
         u (Sum.inl.inj (finSumFinEquiv.injective h))
       have ai:finSumFinEquiv (Sum.inl ((zm ^ j) sm))≠ i2:=fun h =>
         Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have w:z1 (finSumFinEquiv (Sum.inl ((zm ^ j) sm))) =
           finSumFinEquiv (Sum.inl (zm ((zm ^ j) sm))):=by
         change _e zm z4 (swap i1 i2 (finSumFinEquiv (Sum.inl ((zm ^ j) sm))))=_;rw [swap_apply_of_ne_of_ne ah ai,_v]
       rw [show o ((zm ^ j) sm)=e (finSumFinEquiv (Sum.inl ((zm ^ j) sm))) from rfl,
         (k _).2.2,w]
       congr 2;rw [pow_succ',Perm.mul_apply]
   have a : ∀ v:Fin (d+4 * m),x' (o v)=o (xm v):=fun v => by
     show x' (e (finSumFinEquiv (Sum.inl v)))=e (finSumFinEquiv (Sum.inl (xm v)))
     rw [(k _).1,_v]
   refine ⟨x',y',z',o pm,o sm,r,a6,
     by rw [a7,ac],by rw [a8,af],by rw [a9,ag],
     by rw [show o pm=e (finSumFinEquiv (Sum.inl pm)) from rfl,(aa _).1,_o,a2],
     fun h => hnem (Sum.inl.inj (finSumFinEquiv.injective (e.injective h))),
     by rw [a];exact fun h => hxselfm (Sum.inl.inj (finSumFinEquiv.injective (e.injective h))),
     by rw [a,hx_stepm,f self_step i],
     by rw [a,hx_distm,f dist0 (le_refl _)]⟩
private lemma _cc :
   ∃ (x y z:Perm (Fin 5)) (p_one self_dart:Fin 5),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=Multiset.replicate 2 2+{1} ∧
     fullCycleType y={5}∧fullCycleType z={5} ∧
     oL x p_one=1∧p_one≠ self_dart∧x self_dart≠ self_dart ∧
     x self_dart=(z ^ 2) self_dart∧x p_one=(z ^ 3) self_dart:=by
 rcases _bb with ⟨x4,y4,z4,r,a0,a1,s,n,a,b,_⟩;let x1:Perm (Fin 1):=1;let y1:Perm (Fin 1):=1;let z1:Perm (Fin 1):=1
 have d:x1 * y1 * z1=1:=by simp [x1,y1,z1]
 have t:Transitive x1 y1 z1:=by
   rw [_B d];intro i j;exact ⟨1,Subgroup.one_mem _,Subsingleton.elim i j⟩
 have g:fullCycleType x1={1} :=
   _I (0:Fin 1) ((_x x1 0).mpr rfl)
 have o:fullCycleType y1={1}:=g;have p:fullCycleType z1={1}:=g;let i1:Fin (1+4):=finSumFinEquiv (Sum.inl (0:Fin 1));let i2:Fin (1+4):=finSumFinEquiv (Sum.inr (x4 0));let j1:Fin (1+4):=finSumFinEquiv (Sum.inl (z1 0));let j2:Fin (1+4):=finSumFinEquiv (Sum.inr (z4 (x4 0)));have a2:=_b8 d r t a0 (0:Fin 1) (x4 0);set x':=_e x1 x4;set y':=_e y1 y4 * swap j1 j2;set z':=_e z1 z4 * swap i1 i2
 have u:fullCycleType x'=Multiset.replicate 2 2+{1}:=by
   rw [_k,g,a1];decide
 have a3 : ¬ (_e y1 y4).SameCycle j1 j2:=_g y1 y4 _ _;have a4 : ¬ (_e z1 z4).SameCycle i1 i2:=_g z1 z4 _ _
 have v:fullCycleType y'={5}:=by
   have h:=_n (_e y1 y4) a3
   rw [_k,o,s,_o,_G,
     _f o _,_f s _] at h
   have h1:fullCycleType y'+({1}+{4})={5}+({1}+{4}):=by
     have hp:({1,4}:Multiset ℕ)={1}+{4}:=rfl;rw [hp] at h;simpa [y',add_assoc,add_comm,add_left_comm] using h
   exact add_right_cancel h1
 have w:fullCycleType z'={5}:=by
   have h:=_n (_e z1 z4) a4
   rw [_k,p,n,_o,_G,
     _f p _,_f n _] at h
   have h1:fullCycleType z'+({1}+{4})={5}+({1}+{4}):=by
     have hp:({1,4}:Multiset ℕ)={1}+{4}:=rfl;rw [hp] at h;simpa [z',add_assoc,add_comm,add_left_comm] using h
   exact add_right_cancel h1
 let p_one:Fin 5:=finSumFinEquiv (Sum.inl (0:Fin 1):Fin 1 ⊕ Fin 4);let self_dart:Fin 5:=finSumFinEquiv (Sum.inr (0:Fin 4):Fin 1 ⊕ Fin 4)
 have k:z4 0≠ x4 0:=by
   rw [a];intro a6;have h0:(0:Fin 4)=z4 0:=z4.injective a6;have hoL:=_f n (0:Fin 4);have hoL1:=(_x z4 0).mpr h0.symm;omega
 have e:z' self_dart=finSumFinEquiv (Sum.inr (z4 0)):=by
   have l:self_dart≠ i1:=fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have m:self_dart≠ i2:=fun h => b (Sum.inr.inj (finSumFinEquiv.injective h)).symm;change _e z1 z4 (swap i1 i2 self_dart)=_;rw [swap_apply_of_ne_of_ne l m,_F]
 have f:z' (finSumFinEquiv (Sum.inr (z4 0)))=finSumFinEquiv (Sum.inr (x4 0)):=by
   have l:finSumFinEquiv (Sum.inr (z4 0))≠ i1:=fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have m:finSumFinEquiv (Sum.inr (z4 0))≠ i2:=fun h => k (Sum.inr.inj (finSumFinEquiv.injective h));change _e z1 z4 (swap i1 i2 (finSumFinEquiv (Sum.inr (z4 0))))=_;rw [swap_apply_of_ne_of_ne l m,_F,← a]
 have q:z' (finSumFinEquiv (Sum.inr (x4 0)))=p_one:=by
   change _e z1 z4 (swap i1 i2 i2)=p_one;rw [swap_apply_right,_v];rfl
 refine ⟨x',y',z',p_one,self_dart,a2.1,a2.2,u,v,w,
   by rw [_o];exact (_x x1 0).mpr rfl,
   fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h),
   by rw [_F];exact fun h => b (Sum.inr.inj (finSumFinEquiv.injective h)),
   by rw [pow_two,Perm.mul_apply,e,f,_F],
   by
     have a5:(z' ^ 3) self_dart=p_one:=by
       calc (z' ^ 3) self_dart=z' ((z' ^ 2) self_dart):=by rw [show (3 : ℕ)=2+1 from rfl,pow_succ',Perm.mul_apply]
         _=z' (z' (z' self_dart)):=by congr 1
         _=p_one:=by rw [e,f,q]
     rw [a5];exact _v x1 x4 (0:Fin 1)⟩
private lemma _cb {f0 : ℕ} (hf0:3≤ f0) (g:f0 % 2=1) :
   ∃ (x y z:Perm (Fin f0)) (p_one self_dart:Fin f0),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={f0}∧fullCycleType y={f0}∧fullCycleType z={f0} ∧
     oL x p_one=f0∧p_one≠ self_dart∧x self_dart≠ self_dart ∧
     x self_dart=(z ^ 1) self_dart∧x p_one=(z ^ 2) self_dart:=by
 have a:0 < f0:=by omega
 let r:=_H f0 a;let x:Perm (Fin f0):=r;let z:Perm (Fin f0):=r;let y:Perm (Fin f0):=(r * r)⁻¹
 have d:x * y * z=1:=by
   simp only [x,y,z,mul_inv_rev];group
 have n:Transitive x y z:=_ax a d
 have l:fullCycleType r={f0} :=
   _I ⟨0,a⟩ (_bh f0 a _)
 have o:fullCycleType y={f0}:=by
   rw [show y=(r ^ 2)⁻¹ by simp [y,pow_two]]
   apply _I ⟨0,a⟩;rw [_cu];rcases _A (r ^ 2) ⟨0,a⟩ with ⟨j,k,_,_⟩
   have b:((r ^ 2) ^ f0) ⟨0,a⟩=⟨0,a⟩:=by
     ext;rw [← pow_mul,_ad];simp [Nat.mul_mod_left]
   have hle:oL (r ^ 2) ⟨0,a⟩≤ f0:=Nat.le_of_dvd a (k f0 b)
   have e:f0 ∣ 2 * oL (r ^ 2) ⟨0,a⟩:=by
     have f:=congrArg Fin.val j;rw [← pow_mul,_ad,zero_add] at f;exact Nat.dvd_of_mod_eq_zero f
   have i:Nat.Coprime f0 2:=by
     rw [Nat.coprime_comm];exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr g)
   have hge:f0≤ oL (r ^ 2) ⟨0,a⟩ :=
     Nat.le_of_dvd (_aF _ _) (i.dvd_of_dvd_mul_left e)
   omega
 let self_dart:Fin f0:=⟨0,a⟩
 let p_one:Fin f0:=⟨1,by omega⟩
 have m:p_one≠ self_dart:=fun h => by have:=congrArg Fin.val h;dsimp [p_one,self_dart] at this;omega
 have p:x self_dart=p_one:=by
   ext;change (0+1) % f0=1;rw [Nat.mod_eq_of_lt (by omega)]
 have q:x p_one=⟨2,by omega⟩:=by
   ext;change (1+1) % f0=2;rw [Nat.mod_eq_of_lt (by omega)]
 refine ⟨x,y,z,p_one,self_dart,d,n,l,o,l,
   _bh f0 a p_one,m,by rw [p];exact m,
   by simp [x,z],
   by rw [q];ext;rw [_ad];simp [self_dart,Nat.mod_eq_of_lt (by omega:2 < f0)]⟩
private def _al (m : ℕ):Perm (Fin (2 * m+4)) where
 toFun i :=
   if h0:i.val=0 then ⟨2,by omega⟩
   else if h1:i.val=1 then ⟨3,by omega⟩
   else if h2:i.val=2 then ⟨0,by omega⟩
   else if hn:i.val+1=2 * m+4 then ⟨1,by omega⟩
   else ⟨i.val+1,by omega⟩
 invFun i :=
   if h0:i.val=0 then ⟨2,by omega⟩
   else if h1:i.val=1 then ⟨2 * m+3,by omega⟩
   else if h2:i.val=2 then ⟨0,by omega⟩
   else if h3:i.val=3 then ⟨1,by omega⟩
   else ⟨i.val - 1,by omega⟩
 left_inv i:=by
   ext;dsimp only
   by_cases h0:i.val=0
   · simp only [h0,dite_true];simp
   · by_cases h1:i.val=1
     · simp only [h1,dite_true];simp
     · by_cases h2:i.val=2
       · simp only [h2,dite_true];simp
       · by_cases hn:i.val+1=2 * m+4
         · simp only [h0,h1,h2,hn,dite_false,dite_true]
           have h10:(1 : ℕ)≠ 0:=by omega
           simp only [h10,dite_false];omega
         · simp only [h0,h1,h2,hn,dite_false]
           have ha:i.val+1≠ 0:=by omega
           have hb:i.val+1≠ 1:=by omega
           have hc:i.val+1≠ 2:=by omega
           have hd:i.val+1≠ 3:=by omega
           simp only [ha,hb,hc,hd,dite_false];omega
 right_inv i:=by
   ext;dsimp only
   by_cases h0:i.val=0
   · simp only [h0,dite_true];simp
   · by_cases h1:i.val=1
     · cases i with | mk iv hiv =>
       simp only at h1;subst h1
       have h10 : ¬ (1 : ℕ)=0:=by omega
       have ha : ¬ (2 * m+3 : ℕ)=0:=by omega
       have hb : ¬ (2 * m+3 : ℕ)=1:=by omega
       have hc : ¬ (2 * m+3 : ℕ)=2:=by omega
       have hd:2 * m+3+1=2 * m+4:=by omega
       simp only [h10,ha,hb,hc,hd,dite_false,dite_true]
     · by_cases h2:i.val=2
       · simp only [h2,dite_true];simp
       · by_cases h3:i.val=3
         · simp only [h3,dite_true];simp
         · simp only [h0,h1,h2,h3,dite_false]
           have ha:i.val - 1≠ 0:=by omega
           have hb:i.val - 1≠ 1:=by omega
           have hc:i.val - 1≠ 2:=by omega
           have hd:i.val - 1+1≠ 2 * m+4:=by omega
           simp only [ha,hb,hc,hd,dite_false];omega
private lemma _am (m : ℕ) (i:Fin (2 * m+4)) :
   (_al m i).val =
     if i.val=0 then 2
     else if i.val=1 then 3
     else if i.val=2 then 0
     else if i.val+1=2 * m+4 then 1
     else i.val+1:=by
 change (if _:i.val=0 then (⟨2,_⟩:Fin (2 * m+4))
   else if _:i.val=1 then ⟨3,_⟩
   else if _:i.val=2 then ⟨0,_⟩
   else if _:i.val+1=2 * m+4 then ⟨1,_⟩
   else ⟨i.val+1,_⟩).val=_
 split_ifs <;> rfl
private lemma _bB (m : ℕ) (i:Fin (2 * m+4)) :
   ((_al m)⁻¹ i).val =
     if i.val=0 then 2
     else if i.val=1 then 2 * m+3
     else if i.val=2 then 0
     else if i.val=3 then 1
     else i.val - 1:=by
 change (if _:i.val=0 then (⟨2,_⟩:Fin (2 * m+4))
   else if _:i.val=1 then ⟨2 * m+3,_⟩
   else if _:i.val=2 then ⟨0,_⟩
   else if _:i.val=3 then ⟨1,_⟩
   else ⟨i.val - 1,_⟩).val=_
 split_ifs <;> rfl
private lemma _aH (m : ℕ) (v:Fin (2 * m+4)) :
   let y:Perm (Fin (2 * m+4)):=(_al m)⁻¹ * (_H (2 * m+4) (by omega))⁻¹
   (v.val=0→ (y v).val=if m=0 then 1 else 2 * m+2) ∧
   (v.val=1→ (y v).val=2) ∧
   (v.val=2→ (y v).val=2 * m+3) ∧
   (v.val=3→ (y v).val=0) ∧
   (v.val=4→ (y v).val=1) ∧
   (5≤ v.val→ (y v).val=v.val - 2):=by
 intro y
 have d:(y v).val=((_al m)⁻¹ ((_H (2 * m+4) (by omega))⁻¹ v)).val:=rfl
 have a:((_H (2 * m+4) (by omega))⁻¹ v).val=(v.val+(2 * m+4) - 1) % (2 * m+4):=rfl
 simp only [d,_bB];refine ⟨?_,?_,?_,?_,?_,?_⟩
 · intro f
   have b:((_H (2 * m+4) (by omega))⁻¹ v).val=2 * m+3:=by
     rw [a,f,zero_add,Nat.mod_eq_of_lt (by omega)];omega
   rw [b]
   have ha:2 * m+3≠ 0:=by omega
   have hb:2 * m+3≠ 1:=by omega
   have hc:2 * m+3≠ 2:=by omega
   simp only [ha,hb,hc,ite_false]
   by_cases e:m=0
   · subst e;simp
   · have hd:2 * m+3≠ 3:=by omega
     simp only [e,hd,ite_false];omega
 · intro g
   have b:((_H (2 * m+4) (by omega))⁻¹ v).val=0:=by
     rw [a,g,show 1+(2 * m+4) - 1=2 * m+4 by omega,Nat.mod_self]
   rw [b];simp
 · intro h
   have b:((_H (2 * m+4) (by omega))⁻¹ v).val=1:=by
     rw [a,h,show 2+(2 * m+4) - 1=1+(2 * m+4) by omega,
       Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
   rw [b];simp
 · intro i
   have b:((_H (2 * m+4) (by omega))⁻¹ v).val=2:=by
     rw [a,i,show 3+(2 * m+4) - 1=2+(2 * m+4) by omega,
       Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
   rw [b];simp
 · intro j
   have b:((_H (2 * m+4) (by omega))⁻¹ v).val=3:=by
     rw [a,j,show 4+(2 * m+4) - 1=3+(2 * m+4) by omega,
       Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
   rw [b];simp
 · intro hv5
   have b:((_H (2 * m+4) (by omega))⁻¹ v).val=v.val - 1:=by
     rw [a,show v.val+(2 * m+4) - 1=(v.val - 1)+(2 * m+4) by omega,
       Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
   rw [b]
   have ha:v.val - 1≠ 0:=by omega
   have hb:v.val - 1≠ 1:=by omega
   have hc:v.val - 1≠ 2:=by omega
   have hd:v.val - 1≠ 3:=by omega
   simp only [ha,hb,hc,hd,ite_false];omega
private lemma _aN (m : ℕ) (k : ℕ) (hk:k < 2 * m+4) :
   let y:Perm (Fin (2 * m+4)):=(_al m)⁻¹ * (_H (2 * m+4) (by omega))⁻¹
   ((y ^ k) ⟨0,by omega⟩).val =
     if k=0 then 0
     else if k≤ m then 2 * m+4 - 2 * k
     else if k=m+1 then 1
     else if k=m+2 then 2
     else 2 * m+3 - 2 * (k - (m+3)):=by
 intro y
 induction k with
 | zero => rfl
 | succ k ih =>
   rw [pow_succ',Perm.mul_apply]
   have a:=ih (by omega)
   have f:=_aH m ((y ^ k) ⟨0,by omega⟩)
   dsimp only at f
   by_cases l:k=0
   · subst l;have q:=f.1 rfl;rw [q]
     by_cases p:m=0
     · subst p;simp
     · have r:1≤ m:=by omega
       simp [p,r]
   · by_cases hkm:k < m
     · have h1:k≤ m:=by omega
       have hv:((y ^ k) ⟨0,by omega⟩).val=2 * m+4 - 2 * k:=by
         rw [a];simp only [l,h1,ite_false,ite_true]
       have e:=f.2.2.2.2.2 (by rw [hv];omega)
       have h2:k+1≤ m:=by omega
       rw [e,hv];simp only [Nat.succ_ne_zero,h2,ite_false,ite_true];omega
     · by_cases o:k=m
       · subst o
         have s:((y ^ k) ⟨0,by omega⟩).val=4:=by
           rw [a];simp only [l,le_refl,ite_false,ite_true];omega
         have e:=f.2.2.2.2.1 s
         have d : ¬ k+1≤ k:=by omega
         rw [e];simp [d]
       · by_cases i:k=m+1
         · subst i
           have d : ¬ m+1≤ m:=by omega
           have t:((y ^ (m+1)) ⟨0,by omega⟩).val=1:=by
             rw [a];simp only [Nat.succ_ne_zero,d,ite_false,ite_true]
           have e:=f.2.1 t
           have b : ¬ m+1+1≤ m:=by omega
           rw [e];simp [b]
         · by_cases j:k=m+2
           · subst j
             have d : ¬ m+2≤ m:=by omega
             have g:m+2≠ m+1:=by omega
             have u:((y ^ (m+2)) ⟨0,by omega⟩).val=2:=by
               rw [a];simp only [Nat.succ_ne_zero,d,g,ite_false,ite_true]
             have e:=f.2.2.1 u
             have b : ¬ m+2+1≤ m:=by omega
             have h:m+2+1≠ m+1:=by omega
             have n:m+2+1≠ m+2:=by omega
             rw [e];simp only [Nat.succ_ne_zero,b,h,n,ite_false];omega
           · have d : ¬ k≤ m:=by omega
             have hv:((y ^ k) ⟨0,by omega⟩).val=2 * m+3 - 2 * (k - (m+3)):=by
               rw [a];simp only [l,d,i,j,ite_false]
             have e:=f.2.2.2.2.2 (by rw [hv];omega)
             have b : ¬ k+1≤ m:=by omega
             have g:k+1≠ m+1:=by omega
             have h:k+1≠ m+2:=by omega
             rw [e,hv];simp only [Nat.succ_ne_zero,b,g,h,ite_false];omega
private lemma _c8 (m : ℕ) :
   let f0:=2 * m+2;let n:=2 * m+4
   ∃ (x y z:Perm (Fin n)) (p_one self_dart:Fin n),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x={f0,2}∧fullCycleType y={n}∧fullCycleType z={n} ∧
     oL x p_one=f0∧p_one≠ self_dart∧x self_dart≠ self_dart ∧
     x self_dart=(z ^ 2) self_dart∧x p_one=(z ^ 3) self_dart:=by
 intro f0 n
 have b:0 < n:=by omega
 let x:Perm (Fin n):=_al m;let z:Perm (Fin n):=_H n b;let y:Perm (Fin n):=x⁻¹ * z⁻¹
 have p:x * y * z=1:=by simp only [y];group
 have a3:Transitive x y z:=_ax b p
 have a4:fullCycleType z={n} :=
   _I ⟨0,b⟩ (_bh n b _)
 let self_dart:Fin n:=⟨0,b⟩
 let p_one:Fin n:=⟨1,by omega⟩
 have v:x self_dart=⟨2,by omega⟩:=by
   ext;rw [_am];rfl
 have a5:x ⟨2,by omega⟩=self_dart:=by
   ext;rw [_am];rfl
 have a1:x p_one=⟨3,by omega⟩:=by
   ext;rw [_am];rfl
 have i:oL x self_dart=2:=by
   rcases _A x self_dart with ⟨_,l,_,_⟩
   have h2:(x ^ 2) self_dart=self_dart:=by rw [pow_two,Perm.mul_apply,v,a5]
   have a2:oL x self_dart≤ 2:=Nat.le_of_dvd (by omega) (l 2 h2)
   have q:=_aF x self_dart
   have hne1:oL x self_dart≠ 1:=fun h => by
     have:=(_x x self_dart).mp h;rw [v] at this;have:=congrArg Fin.val this;dsimp [self_dart] at this;omega
   omega
 have e : ∀ k : ℕ,k < f0→ ((x ^ k) p_one).val=if k=0 then 1 else k+2:=by
   intro k;induction k with
   | zero => intro _;rfl
   | succ k ih =>
     intro hlt
     cases k with
     | zero => simp [a1]
     | succ k' =>
       rw [pow_succ',Perm.mul_apply,_am]
       have d:=ih (by omega)
       have hv:((x ^ (k'+1)) p_one).val=k'+3:=by
         rw [d];simp only [Nat.succ_ne_zero,ite_false]
       rw [hv];dsimp only [f0] at hlt
       have ha:k'+3≠ 0:=by omega
       have hb:k'+3≠ 1:=by omega
       have hc:k'+3≠ 2:=by omega
       have hd:k'+3+1≠ 2 * m+4:=by omega
       simp only [ha,hb,hc,hd,Nat.succ_ne_zero,ite_false]
 have r:(x ^ f0) p_one=p_one:=by
   have f:x ^ f0=x ^ ((f0 - 1)+1):=by congr 1
   rw [f,pow_succ',Perm.mul_apply]
   have d:=e (f0 - 1) (by omega)
   have j:f0 - 1≠ 0:=by dsimp only [f0];omega
   have hv:((x ^ (f0 - 1)) p_one).val=2 * m+3:=by
     rw [d];simp only [j,ite_false];dsimp only [f0];omega
   ext;change (_al m _).val=1
   rw [_am,hv]
   have ha:2 * m+3≠ 0:=by omega
   have hb:2 * m+3≠ 1:=by omega
   have hc:2 * m+3≠ 2:=by omega
   have hd:2 * m+3+1=2 * m+4:=by omega
   simp only [ha,hb,hc,hd,ite_false,ite_true]
 have g:oL x p_one=f0:=by
   rcases _A x p_one with ⟨o,l,_,_⟩
   have a2:oL x p_one≤ f0:=Nat.le_of_dvd (by omega) (l f0 r)
   have q:=_aF x p_one
   by_contra hne
   have hlt:oL x p_one < f0:=by omega
   have a:=e (oL x p_one) hlt;rw [o] at a
   have j:oL x p_one≠ 0:=by omega
   simp only [j,ite_false] at a;have hpv:p_one.val=1:=rfl;omega
 have s : ¬ x.SameCycle p_one self_dart:=by
   intro ac;have t:self_dart ∈ _J x p_one:=_y.mpr ac;rw [(_A x p_one).2.2.2,g,mem_image] at t;rcases t with ⟨k,hk,a0⟩;have a:=e k (mem_range.mp hk);rw [a0] at a;have a6:self_dart.val=0:=rfl;rw [a6] at a
   by_cases ab:k=0 <;> simp only [ab,ite_true,ite_false] at a <;> omega
 have a7:fullCycleType x={f0,2}:=by
   have h:=_aT s (by rw [g,i])
   rw [g,i] at h;exact h
 have w:(y ^ n) self_dart=self_dart:=by
   have f:y ^ n=y ^ ((n - 1)+1):=by congr 1
   rw [f,pow_succ',Perm.mul_apply]
   have d:=_aN m (n - 1) (by omega)
   dsimp only at d
   have a8:((y ^ (n - 1)) self_dart).val=3:=by
     change ((y ^ (n - 1)) ⟨0,by omega⟩).val=3
     rw [d];dsimp only [n]
     have ha:2 * m+4 - 1≠ 0:=by omega
     have hb : ¬ 2 * m+4 - 1≤ m:=by omega
     have hc:2 * m+4 - 1≠ m+1:=by omega
     have hd:2 * m+4 - 1≠ m+2:=by omega
     simp only [ha,hb,hc,hd,ite_false];omega
   ext;exact (_aH m _).2.2.2.1 a8
 have u:oL y self_dart=n:=by
   rcases _A y self_dart with ⟨o,l,_,_⟩;have a2:oL y self_dart≤ n:=Nat.le_of_dvd b (l n w);have q:=_aF y self_dart
   by_contra hne
   have hlt:oL y self_dart < n:=by omega
   have a:=_aN m (oL y self_dart) hlt;dsimp only at a
   have a9:((y ^ oL y self_dart) ⟨0,by omega⟩).val=0:=by
     change ((y ^ oL y self_dart) self_dart).val=0;rw [o]
   rw [a9] at a
   have j:oL y self_dart≠ 0:=by omega
   simp only [j,ite_false] at a
   by_cases h1:oL y self_dart≤ m
   · simp only [h1,ite_true] at a;omega
   · simp only [h1,ite_false] at a
     by_cases h2:oL y self_dart=m+1
     · simp only [h2,ite_true] at a;omega
     · simp only [h2,ite_false] at a
       by_cases h3:oL y self_dart=m+2
       · simp only [h3,ite_true] at a;omega
       · simp only [h3,ite_false] at a;dsimp only [n] at hlt;omega
 have aa:fullCycleType y={n}:=_I self_dart u
 refine ⟨x,y,z,p_one,self_dart,p,a3,a7,aa,a4,g,
   fun h => by have:(1 : ℕ)=0:=congrArg Fin.val h;omega,
   by rw [v];intro h;have:(2 : ℕ)=0:=congrArg Fin.val h;omega,
   by rw [v];ext;rw [_ad];simp [self_dart,Nat.mod_eq_of_lt (by omega:2 < n)],
   by rw [a1];ext;rw [_ad];simp [self_dart,Nat.mod_eq_of_lt (by omega:3 < n)]⟩
private lemma _cp {h s f0 k0 : ℕ} (hh:1≤ h) (hf0:1≤ f0)
   (hsum:f0+k0=2 * h+1) :
   let d0:=f0+2 * k0+s;let dist0:=if f0=1 then 3 else if f0 % 2=1 then 2 else 3;let self_step:=if f0=1 then 2 else if f0 % 2=1 then 1 else 2
   ∃ (x y z:Perm (Fin d0)) (p_one self_dart:Fin d0),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(if f0=1 then Multiset.replicate k0 2+Multiset.replicate (s+1) 1
       else f0::ₘ(Multiset.replicate k0 2+Multiset.replicate s 1)) ∧
     fullCycleType y={d0} ∧
     fullCycleType z={d0} ∧
     oL x p_one=f0 ∧
     p_one≠ self_dart ∧
     x self_dart≠ self_dart ∧
     x self_dart=(z ^ self_step) self_dart ∧
     x p_one=(z ^ dist0) self_dart ∧
     dist0+1≤ d0:=by
 intro d0 dist0 self_step
 by_cases a0:f0=1
 · subst a0
   have hk0:k0=2 * h:=by omega
   rcases _cc with ⟨x0,y0,z0,p0,s0,g,r,t,u,v,
     hoLp0,hne0,hxself0,hstep0,hdist0⟩
   rcases _aB g r u v p0 s0 3 2 (by omega) (by omega)
     hne0 hxself0 hstep0 hdist0 (h - 1) with
     ⟨x1,y1,z1,p1,s1,hxyz1,htr1,hfx1,hfy1,hfz1,hoLp1,hne1,hxself1,hstep1,hdist1⟩
   rcases _ao hxyz1 htr1 hfy1 hfz1 p1 s1 3 2 (by omega) (by omega)
     hne1 hxself1 hstep1 hdist1 s with
     ⟨x2,y2,z2,p2,s2,hxyz2,htr2,hfx2,hfy2,hfz2,hoLp2,hne2,hxself2,hstep2,hdist2⟩
   have d:5+4 * (h - 1)+s=d0:=by dsimp only [d0];omega
   rcases _z d hxyz2 htr2 with
     ⟨f,i,k,l,n,a,_,o⟩
   set e:=finCongr d
   have b : ∀ j : ℕ,((e.permCongr z2) ^ j) (e s2)=e ((z2 ^ j) s2):=by
     intro j;induction j with
     | zero => rfl
     | succ j ih =>
       rw [pow_succ',Perm.mul_apply,ih,(a _).2.2,pow_succ',Perm.mul_apply]
   refine ⟨e.permCongr x2,e.permCongr y2,e.permCongr z2,e p2,e s2,f,i,
     ?_,by rw [l,hfy2,d],by rw [n,hfz2,d],
     by rw [(o _).1,hoLp2,hoLp1,hoLp0],
     fun h => hne2 (e.injective h),
     by rw [(a _).1];exact fun h => hxself2 (e.injective h),
     by simp only [self_step,ite_true];rw [(a _).1,hstep2,b],
     by simp only [dist0,ite_true];rw [(a _).1,hdist2,b],
     by dsimp only [dist0,d0];simp only [ite_true];omega⟩
   simp only [ite_true];rw [k,hfx2,hfx1,t,replicate_succ 1 s,← _a]
   have q:Multiset.replicate 2 2+Multiset.replicate (2 * (h - 1)) 2 =
       Multiset.replicate k0 2:=by
     rw [← replicate_add];congr 1;omega
   calc Multiset.replicate 2 2+{1}+Multiset.replicate (2 * (h - 1)) 2+Multiset.replicate s 1
       = (Multiset.replicate 2 2+Multiset.replicate (2 * (h - 1)) 2) +
           (Multiset.replicate s 1+{1}):=by ac_rfl
     _=Multiset.replicate k0 2+(Multiset.replicate s 1+{1}):=by rw [q]
 · by_cases p:f0 % 2=1
   · have a5:3≤ f0:=by omega
     have w:k0=2 * (k0 / 2):=by omega
     rcases _cb a5 p with ⟨x0,y0,z0,p0,s0,g,r,t,u,v,
       hoLp0,hne0,hxself0,hstep0,hdist0⟩
     rcases _aB g r u v p0 s0 2 1 (by omega) (by omega)
       hne0 hxself0 hstep0 hdist0 (k0 / 2) with
       ⟨x1,y1,z1,p1,s1,hxyz1,htr1,hfx1,hfy1,hfz1,hoLp1,hne1,hxself1,hstep1,hdist1⟩
     rcases _ao hxyz1 htr1 hfy1 hfz1 p1 s1 2 1 (by omega) (by omega)
       hne1 hxself1 hstep1 hdist1 s with
       ⟨x2,y2,z2,p2,s2,hxyz2,htr2,hfx2,hfy2,hfz2,hoLp2,hne2,hxself2,hstep2,hdist2⟩
     have d:f0+4 * (k0 / 2)+s=d0:=by dsimp only [d0];omega
     rcases _z d hxyz2 htr2 with
       ⟨f,i,k,l,n,a,_,o⟩
     set e:=finCongr d
     have b : ∀ j : ℕ,((e.permCongr z2) ^ j) (e s2)=e ((z2 ^ j) s2):=by
       intro j;induction j with
       | zero => rfl
       | succ j ih =>
         rw [pow_succ',Perm.mul_apply,ih,(a _).2.2,pow_succ',Perm.mul_apply]
     refine ⟨e.permCongr x2,e.permCongr y2,e.permCongr z2,e p2,e s2,f,i,
       ?_,by rw [l,hfy2,d],by rw [n,hfz2,d],
       by rw [(o _).1,hoLp2,hoLp1,hoLp0],
       fun h => hne2 (e.injective h),
       by rw [(a _).1];exact fun h => hxself2 (e.injective h),
       by simp only [self_step,a0,p,ite_false,ite_true];rw [(a _).1,hstep2,b],
       by simp only [dist0,a0,p,ite_false,ite_true];rw [(a _).1,hdist2,b],
       by dsimp only [dist0,d0];simp only [a0,p,ite_false,ite_true];omega⟩
     simp only [a0,ite_false];rw [k,hfx2,hfx1,t,← w,← _a];ac_rfl
   · have hf2:2≤ f0:=by omega
     have a3:f0 % 2=0:=by omega
     let m:=(f0 - 2) / 2
     have a4:2 * m+2=f0:=by omega
     have hk1:1≤ k0:=by omega
     have a1:1+2 * ((k0 - 1) / 2)=k0:=by omega
     rcases _c8 m with ⟨x0,y0,z0,p0,s0,g,r,t,u,v,
       hoLp0,hne0,hxself0,hstep0,hdist0⟩
     rcases _aB g r u v p0 s0 3 2 (by omega) (by omega)
       hne0 hxself0 hstep0 hdist0 ((k0 - 1) / 2) with
       ⟨x1,y1,z1,p1,s1,hxyz1,htr1,hfx1,hfy1,hfz1,hoLp1,hne1,hxself1,hstep1,hdist1⟩
     rcases _ao hxyz1 htr1 hfy1 hfz1 p1 s1 3 2 (by omega) (by omega)
       hne1 hxself1 hstep1 hdist1 s with
       ⟨x2,y2,z2,p2,s2,hxyz2,htr2,hfx2,hfy2,hfz2,hoLp2,hne2,hxself2,hstep2,hdist2⟩
     have d:2 * m+4+4 * ((k0 - 1) / 2)+s=d0:=by dsimp only [d0];omega
     rcases _z d hxyz2 htr2 with
       ⟨f,i,k,l,n,a,_,o⟩
     set e:=finCongr d
     have b : ∀ j : ℕ,((e.permCongr z2) ^ j) (e s2)=e ((z2 ^ j) s2):=by
       intro j;induction j with
       | zero => rfl
       | succ j ih =>
         rw [pow_succ',Perm.mul_apply,ih,(a _).2.2,pow_succ',Perm.mul_apply]
     refine ⟨e.permCongr x2,e.permCongr y2,e.permCongr z2,e p2,e s2,f,i,
       ?_,by rw [l,hfy2,d],by rw [n,hfz2,d],
       by rw [(o _).1,hoLp2,hoLp1,hoLp0,a4],
       fun h => hne2 (e.injective h),
       by rw [(a _).1];exact fun h => hxself2 (e.injective h),
       by simp only [self_step,a0,p,ite_false];rw [(a _).1,hstep2,b],
       by simp only [dist0,a0,p,ite_false];rw [(a _).1,hdist2,b],
       by dsimp only [dist0,d0];simp only [a0,p,ite_false];omega⟩
     simp only [a0,ite_false];rw [k,hfx2,hfx1,t,a4]
     have q:({2}:Multiset ℕ)+Multiset.replicate (2 * ((k0 - 1) / 2)) 2 =
         Multiset.replicate k0 2:=by
       rw [show ({2}:Multiset ℕ)=Multiset.replicate 1 2 from rfl,← replicate_add,a1]
     have a2:({f0,2}:Multiset ℕ)={f0}+{2}:=rfl;rw [a2,← _a]
     calc {f0}+{2}+Multiset.replicate (2 * ((k0 - 1) / 2)) 2+Multiset.replicate s 1
         = ({2}+Multiset.replicate (2 * ((k0 - 1) / 2)) 2)+Multiset.replicate s 1+{f0}:=by ac_rfl
       _=Multiset.replicate k0 2+Multiset.replicate s 1+{f0}:=by rw [q]
private lemma _a6 {d : ℕ} {p:Perm (Fin d)}
   (hp:fullCycleType p={d}) (u v:Fin d):p.SameCycle u v:=by
 have b:oL p u=d:=_f hp u
 have a:_J p u=Finset.univ :=
   Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];exact b)
 rw [← _y,a];exact mem_univ v
private lemma _bS {d : ℕ} {x y z:Perm (Fin d)}
   (ao:x * y * z=1) (b0:Transitive x y z)
   (b1:fullCycleType y={d}) (ay:fullCycleType z={d})
   (p_one self_dart:Fin d) (dist0 self_step : ℕ)
   (p:self_step≤ dist0) (aa:dist0 < d)
   (b2:p_one≠ self_dart) (a0:x self_dart≠ self_dart)
   (s:x self_dart=(z ^ self_step) self_dart)
   (t:x p_one=(z ^ dist0) self_dart) (m2_ones : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+2 * m2_ones)))
     (p_one' self_dart':Fin (d+2 * m2_ones))
     (ones2:Fin m2_ones→ Fin (d+2 * m2_ones)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate m2_ones 2 ∧
     fullCycleType y'={d+2 * m2_ones} ∧
     fullCycleType z'=(d+m2_ones)::ₘMultiset.replicate m2_ones 1 ∧
     oL z' self_dart'=d+m2_ones ∧
     oL x' p_one'=oL x p_one ∧
     p_one'≠ self_dart' ∧
     x' self_dart'≠ self_dart' ∧
     x' self_dart'=(z' ^ self_step) self_dart' ∧
     x' p_one'=(z' ^ dist0) self_dart' ∧
     (∀ j:Fin m2_ones,oL z' (ones2 j)=1 ∧ ¬ z'.SameCycle self_dart' (ones2 j)) ∧
     (∀ j1 j2:Fin m2_ones,j1≠ j2→ ¬ z'.SameCycle (ones2 j1) (ones2 j2)):=by
 induction m2_ones with
 | zero =>
   refine ⟨x,y,z,p_one,self_dart,Fin.elim0,ao,b0,by simp,b1,by simpa using ay,
     _f ay self_dart,rfl,b2,a0,s,t,
     fun j => j.elim0,fun j => j.elim0⟩
 | succ m ih =>
   rcases ih with ⟨xm,ym,zm,pm,sm,f,ae,ar,as,af,au,w,ag,
     hnem,hxselfm,hstepm,hdistm,hones_oL,hones_disj⟩
   set pz:=zm⁻¹ sm
   rcases _bI ae ar pz with
     ⟨x1,y1,z1,ι1,a1,ah,av,aw,ai,a6,a7,an,ax,
       hx1_all,hz1_ne,_,_,hz1_same,hz1_diff⟩
   have a:zm.SameCycle pz sm:=⟨1,by simp [pz]⟩
   have q:oL zm pz=d+m:=by rw [_b a,w]
   have ab:fullCycleType y1={d+2 * m+2}:=by
     rw [_f af _,af] at ai
     have h2:fullCycleType y1+{d+2 * m}={d+2 * m+2}+{d+2 * m}:=by
       simpa [add_comm] using ai
     exact add_right_cancel h2
   have ac:fullCycleType z1=(d+m+1)::ₘMultiset.replicate (m+1) 1:=by
     rw [q,au] at a6
     have hp:({1,d+m+1}:Multiset ℕ)={1}+{d+m+1}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     rw [hp] at a6
     have h2:fullCycleType z1+{d+m} =
         ((d+m+1)::ₘMultiset.replicate (m+1) 1)+{d+m}:=by
       rw [replicate_succ 1 m,← _a,← _a]
       calc fullCycleType z1+{d+m}
           = (d+m)::ₘMultiset.replicate m 1+({1}+{d+m+1}):=a6
         _=(Multiset.replicate m 1+{d+m})+({1}+{d+m+1}):=by
               rw [← _a]
         _=(Multiset.replicate m 1+{1}+{d+m+1})+{d+m}:=by ac_rfl
         _=((Multiset.replicate m 1+{1})+{d+m+1})+{d+m}:=rfl
     exact add_right_cancel h2
   have i:=(_A zm sm).2.2.1;rw [w] at i
   have k : ∀ j : ℕ,j≤ dist0→ (z1 ^ j) (ι1 sm) = ι1 ((zm ^ j) sm):=by
     intro j;induction j with
     | zero => intro _;rfl
     | succ j ihj =>
       intro hle
       rw [pow_succ',Perm.mul_apply,ihj (by omega)]
       have a2:(zm ^ j) sm≠ pz:=by
         intro b3
         have h1:(zm ^ (j+1)) sm=sm:=by
           rw [pow_succ',Perm.mul_apply,b3];simp [pz]
         have:=i (j+1) 0 (by omega) (by omega) h1
         omega
       rw [hz1_ne _ a2]
       congr 1;rw [pow_succ',Perm.mul_apply]
   have a3:d+2 * m+2=d+2 * (m+1):=by omega
   rcases _z a3 ah av with
     ⟨a8,aj,ak,al,am,b,g,n⟩
   set e:=finCongr a3;set x':=e.permCongr x1;set y':=e.permCongr y1;set z':=e.permCongr z1
   have l : ∀ j : ℕ,(z' ^ j) (e (ι1 sm))=e ((z1 ^ j) (ι1 sm)):=by
     intro j;induction j with
     | zero => rfl
     | succ j ihj =>
       rw [pow_succ',Perm.mul_apply,ihj,(b _).2.2,pow_succ',Perm.mul_apply]
   let r:Fin (m+1)→ Fin (d+2 * (m+1)):=fun j =>
     if hj:j.val < m then e (ι1 (f ⟨j.val,hj⟩)) else e a1
   have o:z1.SameCycle (ι1 pz) (ι1 sm):=(hz1_same sm a).1
   refine ⟨x',y',z',e (ι1 pm),e (ι1 sm),r,a8,aj,
     by rw [ak,aw,as,replicate_succ 2 m,← _a];ac_rfl,
     by rw [al,ab,a3],
     by rw [am,ac,Nat.add_assoc],
     by rw [(n _).2.2,(hz1_same sm a).2.1,q];omega,
     by rw [(n _).1,(hx1_all pm).2.1,ag],
     fun h => hnem (ι1.injective (e.injective h)),
     by rw [(b _).1,(hx1_all sm).1];exact fun h => hxselfm (ι1.injective (e.injective h)),
     by rw [(b _).1,(hx1_all sm).1,hstepm,l,k self_step p],
     by rw [(b _).1,(hx1_all pm).1,hdistm,l,k dist0 (le_refl _)],
     ?_,?_⟩
   · intro j;dsimp only [r]
     by_cases hj:j.val < m
     · simp only [hj,dite_true];have ho:=hones_oL ⟨j.val,hj⟩;have a4 : ¬ zm.SameCycle pz (f ⟨j.val,hj⟩):=fun h => ho.2 (a.symm.trans h);have az:=hz1_diff _ a4
       refine ⟨by rw [(n _).2.2,az.2.2.1,ho.1],fun h => ?_⟩
       exact az.1 (o.trans ((g _ _).2.2.mp h))
     · simp only [hj,dite_false]
       refine ⟨by rw [(n _).2.2,a7],fun h => ?_⟩
       exact (hz1_same sm a).2.2 ((g _ _).2.2.mp h).symm
   · intro j1 j2 v;dsimp only [r]
     by_cases u:j1.val < m <;> by_cases a9:j2.val < m
     · simp only [u,a9,dite_true]
       have ap:(⟨j1.val,u⟩:Fin m)≠ ⟨j2.val,a9⟩:=fun h =>
         v (Fin.ext (congrArg (Fin.val:Fin m→ ℕ) h))
       have a5 : ¬ zm.SameCycle pz (f ⟨j1.val,u⟩):=fun h =>
         (hones_oL ⟨j1.val,u⟩).2 (a.symm.trans h)
       intro ad;have h1:=(g _ _).2.2.mp ad;exact hones_disj _ _ ap (((hz1_diff _ a5).2.2.2 _).mp h1)
     · simp only [u,a9,dite_true,dite_false]
       have a5 : ¬ zm.SameCycle pz (f ⟨j1.val,u⟩):=fun h =>
         (hones_oL ⟨j1.val,u⟩).2 (a.symm.trans h)
       intro ad;exact (hz1_diff _ a5).2.1 ((g _ _).2.2.mp ad).symm
     · simp only [u,a9,dite_false,dite_true]
       have aq : ¬ zm.SameCycle pz (f ⟨j2.val,a9⟩):=fun h =>
         (hones_oL ⟨j2.val,a9⟩).2 (a.symm.trans h)
       intro ad;exact (hz1_diff _ aq).2.1 ((g _ _).2.2.mp ad)
     · exfalso;exact v (Fin.ext (by omega))
private lemma _bR {d L0 n_fix : ℕ} {x y z:Perm (Fin d)}
   (af:x * y * z=1) (ao:Transitive x y z)
   (ap:fullCycleType y={d})
   (aq:fullCycleType z=L0::ₘMultiset.replicate n_fix 1)
   (p_cur self_dart:Fin d) (ones_fix:Fin n_fix→ Fin d)
   (a3:oL z self_dart=L0)
   (n : ∀ j:Fin n_fix,oL z (ones_fix j)=1 ∧ ¬ z.SameCycle self_dart (ones_fix j))
   (g : ∀ j1 j2:Fin n_fix,j1≠ j2→ ¬ z.SameCycle (ones_fix j1) (ones_fix j2))
   (dist0 self_step : ℕ)
   (a4:self_step≤ dist0) (a5:dist0 < L0)
   (ar:p_cur≠ self_dart) (a1:x self_dart≠ self_dart)
   (o:x self_dart=(z ^ self_step) self_dart)
   (p:x p_cur=(z ^ dist0) self_dart) (m1_ones : ℕ) :
   ∃ (x' y' z':Perm (Fin (d+m1_ones)))
     (p_cur' self_dart':Fin (d+m1_ones))
     (ones_fix':Fin n_fix→ Fin (d+m1_ones))
     (ones1:Fin m1_ones→ Fin (d+m1_ones)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'+{oL x p_cur}=fullCycleType x+{oL x p_cur+m1_ones} ∧
     fullCycleType y'={d+m1_ones} ∧
     fullCycleType z'=L0::ₘMultiset.replicate (n_fix+m1_ones) 1 ∧
     oL z' self_dart'=L0 ∧
     oL x' p_cur'=oL x p_cur+m1_ones ∧
     p_cur'≠ self_dart' ∧
     x' self_dart'≠ self_dart' ∧
     x' self_dart'=(z' ^ self_step) self_dart' ∧
     x' p_cur'=(z' ^ dist0) self_dart' ∧
     (∀ j:Fin n_fix,oL z' (ones_fix' j)=1 ∧ ¬ z'.SameCycle self_dart' (ones_fix' j)) ∧
     (∀ j:Fin m1_ones,oL z' (ones1 j)=1 ∧ ¬ z'.SameCycle self_dart' (ones1 j) ∧
       x'.SameCycle p_cur' (ones1 j)) ∧
     (∀ j1 j2:Fin n_fix,j1≠ j2→ ¬ z'.SameCycle (ones_fix' j1) (ones_fix' j2)) ∧
     (∀ j1 j2:Fin m1_ones,j1≠ j2→ ¬ z'.SameCycle (ones1 j1) (ones1 j2)) ∧
     (∀ j1:Fin n_fix,∀ j2:Fin m1_ones,¬ z'.SameCycle (ones_fix' j1) (ones1 j2)):=by
 induction m1_ones with
 | zero =>
   refine ⟨x,y,z,p_cur,self_dart,ones_fix,Fin.elim0,af,ao,by simp,ap,
     by simpa using aq,a3,rfl,ar,a1,o,p,
     n,fun j => j.elim0,g,fun j => j.elim0,fun _ j => j.elim0⟩
 | succ m ih =>
   rcases ih with ⟨xm,ym,zm,pm,sm,a7,a8,a9,ak,al,aa,am,u,v,
     hnem,hxselfm,hstepm,hdistm,hfixm_oL,honesm_oL,hfixm_disj,honesm_disj,hcrossm⟩
   have a6:zm.SameCycle sm (xm pm):=by rw [hdistm];exact _q rfl
   have s:oL zm (xm pm)=L0:=by rw [← _b a6,u]
   have q:1≤ L0:=by omega
   rcases _av a9 ak pm L0 q (by rw [s]) with
     ⟨a2,ab,ac,_,k,w,a0,an,r,ae,l,_,
       _,_,_,_,_,h1_oLz0,_,h1_zeq,_,_,_⟩
   set x':=_u xm * swap pm.succ (0:Fin (d+m+1));set y':=_u ym * swap ((zm ^ (oL zm (xm pm)+1 - L0)) (xm pm)).succ (0:Fin (d+m+1))
   set z':=swap ((zm ^ (oL zm (xm pm)+1 - L0)) (xm pm)).succ (0:Fin (d+m+1)) *
     swap (zm (xm pm)).succ (0:Fin (d+m+1)) * _u zm
   have a:z'=_u zm:=h1_zeq s.symm
   have ag:fullCycleType x'+{oL x p_cur}=fullCycleType x+{oL x p_cur+(m+1)}:=by
     rw [v] at w
     have h2:fullCycleType x'+{oL x p_cur+m}+{oL x p_cur} =
         fullCycleType xm+{oL x p_cur+m+1}+{oL x p_cur}:=congrArg (· + {oL x p_cur}) w
     have h3:fullCycleType xm+{oL x p_cur+m+1}+{oL x p_cur} =
         (fullCycleType xm+{oL x p_cur})+{oL x p_cur+(m+1)}:=by
       rw [show oL x p_cur+m+1=oL x p_cur+(m+1) by omega];ac_rfl
     rw [h3,al] at h2
     have h4:(fullCycleType x'+{oL x p_cur})+{oL x p_cur+m} =
         (fullCycleType x+{oL x p_cur+(m+1)})+{oL x p_cur+m}:=by
       calc (fullCycleType x'+{oL x p_cur})+{oL x p_cur+m}
           = fullCycleType x'+{oL x p_cur+m}+{oL x p_cur}:=by ac_rfl
         _=fullCycleType x+{oL x p_cur+m}+{oL x p_cur+(m+1)}:=h2
         _=(fullCycleType x+{oL x p_cur+(m+1)})+{oL x p_cur+m}:=by ac_rfl
     exact add_right_cancel h4
   have ah:fullCycleType y'={d+(m+1)}:=by
     rw [_f aa _,aa] at a0
     have h2:fullCycleType y'+{d+m}={d+(m+1)}+{d+m}:=by
       rw [show d+(m+1)=d+m+1 by omega];simpa [add_comm] using a0
     exact add_right_cancel h2
   have ai:fullCycleType z'=L0::ₘMultiset.replicate (n_fix+(m+1)) 1:=by
     rw [a,_O,am,show n_fix+(m+1)=(n_fix+m)+1 by omega,
       replicate_succ 1 (n_fix+m),← _a,← _a,
       ← _a];ac_rfl
   have b : ∀ j : ℕ,(z' ^ j) sm.succ=((zm ^ j) sm).succ:=by
     intro j;rw [a,← _ck,_K]
   let e:Fin (m+1)→ Fin (d+(m+1)):=fun j =>
     if hj:j.val < m then (a8 ⟨j.val,hj⟩).succ else (0:Fin (d+m+1))
   refine ⟨x',y',z',(0:Fin (d+m+1)),sm.succ,fun j => (a7 j).succ,e,
     a2,ab,ag,ah,ai,
     by rw [a,_C,u],
     by rw [r,v];omega,
     (Fin.succ_ne_zero _).symm,
     by rw [k sm hnem.symm];exact fun h => hxselfm (Fin.succ_injective _ h),
     by rw [k sm hnem.symm,hstepm,b],
     by rw [ac,hdistm,b],
     ?_,?_,?_,?_,?_⟩
   · intro j;have ho:=hfixm_oL j
     exact ⟨by rw [a,_C,ho.1],
       fun h => ho.2 ((_s zm sm (a7 j)).mp (a ▸ h))⟩
   · intro j;dsimp only [e]
     by_cases hj:j.val < m
     · simp only [hj,dite_true];have ho:=honesm_oL ⟨j.val,hj⟩
       exact ⟨by rw [a,_C,ho.1],
         fun h => ho.2.1 ((_s zm sm _).mp (a ▸ h)),
         (l _ ho.2.2).1⟩
     · simp only [hj,dite_false]
       exact ⟨by rw [a,_T],
         fun h => _m zm sm (a ▸ h),
         SameCycle.refl _ _⟩
   · intro j1 j2 f i;exact hfixm_disj j1 j2 f ((_s zm _ _).mp (a ▸ i))
   · intro j1 j2 f;dsimp only [e]
     by_cases ad:j1.val < m <;> by_cases t:j2.val < m
     · simp only [ad,t,dite_true];intro i
       have aj:(⟨j1.val,ad⟩:Fin m)≠ ⟨j2.val,t⟩:=fun h =>
         f (Fin.ext (congrArg (Fin.val:Fin m→ ℕ) h))
       exact honesm_disj _ _ aj ((_s zm _ _).mp (a ▸ i))
     · simp only [ad,t,dite_true,dite_false];intro i;exact _m zm _ (a ▸ i)
     · simp only [ad,t,dite_false,dite_true];intro i;exact _m zm _ (a ▸ i).symm
     · exfalso;exact f (Fin.ext (by omega))
   · intro j1 j2;dsimp only [e]
     by_cases t:j2.val < m
     · simp only [t,dite_true];intro i;exact hcrossm j1 ⟨j2.val,t⟩ ((_s zm _ _).mp (a ▸ i))
     · simp only [t,dite_false];intro i;exact _m zm _ (a ▸ i)
private lemma _bU {d : ℕ} {x y z:Perm (Fin d)}
   (ag:x * y * z=1) (bb:Transitive x y z)
   (aw:fullCycleType y={d})
   (tail_rep:Fin d) (cs:List ℕ) (tail_after : ℕ)
   (s : ∀ v ∈ cs,1≤ v) (ae:1≤ tail_after)
   (a4:oL z tail_rep+cs.length=cs.sum+tail_after) :
   ∃ (x' y' z':Perm (Fin (d+cs.length)))
     (ι : Fin d ↪ Fin (d+cs.length))
     (new_reps new_edges:Fin cs.length→ Fin (d+cs.length))
     (tail_end:Fin (d+cs.length)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'+{oL x tail_rep}=fullCycleType x+{oL x tail_rep+cs.length} ∧
     fullCycleType y'={d+cs.length} ∧
     fullCycleType z'+{oL z tail_rep}=fullCycleType z+(tail_after::ₘ(cs:Multiset ℕ)) ∧
     oL x' tail_end=oL x tail_rep+cs.length ∧
     oL z' tail_end=tail_after ∧
     (∀ i:Fin cs.length,oL z' (new_reps i)=cs[i] ∧ ¬ z'.SameCycle tail_end (new_reps i) ∧
       x'.SameCycle tail_end (new_reps i)) ∧
     (∀ i j:Fin cs.length,i≠ j→ ¬ z'.SameCycle (new_reps i) (new_reps j)) ∧
     (∀ i:Fin cs.length,x' (new_edges i)≠ new_edges i ∧
       z'.SameCycle (new_reps i) (x' (new_edges i)) ∧
       (if hlt:i.val+1 < cs.length then z'.SameCycle (new_reps ⟨i.val+1,hlt⟩) (new_edges i)
        else z'.SameCycle tail_end (new_edges i))) ∧
     (∀ hne:0 < cs.length,new_reps ⟨0,hne⟩ = ι tail_rep) ∧
     (∀ hne:0 < cs.length,new_edges ⟨cs.length - 1,by omega⟩=tail_end) ∧
     (cs=[]→ tail_end = ι tail_rep) ∧
     (∀ v:Fin d,x.SameCycle tail_rep v→ x'.SameCycle tail_end (ι v)) ∧
     (∀ v:Fin d,¬ z.SameCycle tail_rep v →
       oL z' (ι v)=oL z v ∧ ¬ z'.SameCycle tail_end (ι v) ∧
       (∀ i:Fin cs.length,¬ z'.SameCycle (new_reps i) (ι v)) ∧
       (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)) ∧
     (∀ v:Fin d,¬ z.SameCycle tail_rep (x v)→ x' (ι v) = ι (x v)):=by
 induction cs generalizing d with
 | nil =>
   have hL:oL z tail_rep=tail_after:=by simpa using a4
   refine ⟨x,y,z,Function.Embedding.refl _,Fin.elim0,Fin.elim0,tail_rep,
     ag,bb,by simp,aw,by simp [hL],by simp,hL,
     fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
     fun h => absurd h (by simp),fun h => absurd h (by simp),fun _ => rfl,
     fun v hv => hv,
     fun v hnv => ⟨rfl,hnv,fun i => i.elim0,fun _ => Iff.rfl⟩,
     fun _ _ => rfl⟩
 | cons a rest ih =>
   have a5:1≤ a:=s a (mem_cons_self ..);have g : ∀ v ∈ rest,1≤ v:=fun v hv => s v (mem_cons_of_mem a hv)
   have af:rest.length≤ rest.sum:=by
     have:=_ai g;omega
   have ah:a≤ oL z tail_rep:=by simp only [length_cons,sum_cons] at a4;omega
   set p:=x⁻¹ tail_rep;have q:x p=tail_rep:=_p x tail_rep
   have r:oL x p=oL x tail_rep:=_b ⟨1,by simp [q]⟩
   rcases _av ag bb p a a5 (by rw [q];exact ah) with
     ⟨h1_mul,h1_tr,h1_x0,_,h1_xne,h1_fx,h1_fy,h1_fz,h1_oLx0,h1_xsc0,h1_xsame,_,
       _,_,_,_,h1_ns0q,h1_oLz0,h1_oLzq,_,_,_,h1_zother⟩
   set x1:=_u x * swap p.succ (0:Fin (d+1));set y1:=_u y * swap ((z ^ (oL z (x p)+1 - a)) (x p)).succ (0:Fin (d+1))
   set z1:=swap ((z ^ (oL z (x p)+1 - a)) (x p)).succ (0:Fin (d+1)) *
     swap (z (x p)).succ (0:Fin (d+1)) * _u z
   have ax:fullCycleType y1={d+1}:=by
     rw [_f aw _,aw] at h1_fy
     have h2:fullCycleType y1+{d}={d+1}+{d}:=by simpa [add_comm] using h1_fy
     exact add_right_cancel h2
   have ai:oL z1 0+rest.length=rest.sum+tail_after:=by
     rw [h1_oLz0,q];simp only [length_cons,sum_cons] at a4;omega
   rcases ih h1_mul h1_tr ax (0:Fin (d+1)) g ai with
     ⟨x2,y2,z2,ι2,an,a9,ao,aa,ap,a2,aq,a3,ab,ac,
       h2_reps,h2_disj,h2_edges,h2_rep0,h2_elast,h2_nil,h2_xsame,h2_zother,h2_xpres⟩
   have a6:d+1+rest.length=d+(a :: rest).length:=by simp;omega
   rcases _z a6 aa ap with
     ⟨ad,ar,as,au,av,m,b,o⟩
   set e:=finCongr a6;set x':=e.permCongr x2;set y':=e.permCongr y2;set z':=e.permCongr z2
   let ι : Fin d ↪ Fin (d+(a :: rest).length) :=
     ((⟨Fin.succ,Fin.succ_injective _⟩:Fin d ↪ Fin (d+1)).trans ι2).trans e.toEmbedding
   have hι_eq : ∀ v:Fin d,ι v=e (ι2 v.succ):=fun _ => rfl
   let new_reps:Fin (a :: rest).length→ Fin (d+(a :: rest).length):=fun i =>
     if h0:i.val=0 then ι tail_rep
     else e (an ⟨i.val - 1,by simp at i ⊢;omega⟩)
   let new_edges:Fin (a :: rest).length→ Fin (d+(a :: rest).length):=fun i =>
     if h0:i.val=0 then e (ι2 0)
     else e (a9 ⟨i.val - 1,by simp at i ⊢;omega⟩)
   have ay:fullCycleType x'+{oL x tail_rep} =
       fullCycleType x+{oL x tail_rep+(a :: rest).length}:=by
     rw [as];rw [h1_oLx0,r] at a2;rw [r] at h1_fx
     have h1:fullCycleType x2+{oL x tail_rep+1}+{oL x tail_rep} =
         fullCycleType x1+{oL x tail_rep+1+rest.length}+{oL x tail_rep} :=
       congrArg (· + {oL x tail_rep}) a2
     have h2:fullCycleType x1+{oL x tail_rep+1+rest.length}+{oL x tail_rep} =
         (fullCycleType x1+{oL x tail_rep})+{oL x tail_rep+(a :: rest).length}:=by
       rw [show oL x tail_rep+1+rest.length=oL x tail_rep+(a :: rest).length by simp;omega]
       ac_rfl
     rw [h2,h1_fx] at h1
     have h3:(fullCycleType x2+{oL x tail_rep})+{oL x tail_rep+1} =
         (fullCycleType x+{oL x tail_rep+(a :: rest).length})+{oL x tail_rep+1}:=by
       calc (fullCycleType x2+{oL x tail_rep})+{oL x tail_rep+1}
           = fullCycleType x2+{oL x tail_rep+1}+{oL x tail_rep}:=by ac_rfl
         _=fullCycleType x+{oL x tail_rep+1}+{oL x tail_rep+(a :: rest).length}:=h1
         _=(fullCycleType x+{oL x tail_rep+(a :: rest).length})+{oL x tail_rep+1}:=by ac_rfl
     exact add_right_cancel h3
   have az:fullCycleType z'+{oL z tail_rep} =
       fullCycleType z+(tail_after::ₘ((a :: rest:List ℕ):Multiset ℕ)):=by
     rw [av];rw [h1_oLz0,q] at a3;rw [q] at h1_fz
     have hp:({a,oL z tail_rep+1 - a}:Multiset ℕ)={a}+{oL z tail_rep+1 - a}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     rw [hp] at h1_fz
     have h1:fullCycleType z2+{oL z tail_rep+1 - a}+{oL z tail_rep} =
         fullCycleType z1+(tail_after::ₘ(rest:Multiset ℕ))+{oL z tail_rep} :=
       congrArg (· + {oL z tail_rep}) a3
     have h2:fullCycleType z1+(tail_after::ₘ(rest:Multiset ℕ))+{oL z tail_rep} =
         (fullCycleType z1+{oL z tail_rep})+(tail_after::ₘ(rest:Multiset ℕ)):=by ac_rfl
     rw [h2,h1_fz] at h1
     have aj:tail_after::ₘ((a :: rest:List ℕ):Multiset ℕ) =
         (tail_after::ₘ(rest:Multiset ℕ))+{a}:=by
       rw [_a0,← _a,← _a,
         ← _a];ac_rfl
     rw [aj]
     have h3:(fullCycleType z2+{oL z tail_rep})+{oL z tail_rep+1 - a} =
         (fullCycleType z+((tail_after::ₘ(rest:Multiset ℕ))+{a}))+{oL z tail_rep+1 - a}:=by
       calc (fullCycleType z2+{oL z tail_rep})+{oL z tail_rep+1 - a}
           = fullCycleType z2+{oL z tail_rep+1 - a}+{oL z tail_rep}:=by ac_rfl
         _=fullCycleType z+({a}+{oL z tail_rep+1 - a})+(tail_after::ₘ(rest:Multiset ℕ)):=h1
         _=(fullCycleType z+((tail_after::ₘ(rest:Multiset ℕ))+{a}))+{oL z tail_rep+1 - a}:=by ac_rfl
     exact add_right_cancel h3
   have k : ¬ z1.SameCycle (0:Fin (d+1)) tail_rep.succ:=by rw [← q];exact h1_ns0q
   have f:=h2_zother tail_rep.succ k
   have n:x1.SameCycle 0 tail_rep.succ :=
     (h1_xsame tail_rep (by rw [← q];exact ⟨1,by simp⟩)).1
   refine ⟨x',y',z',ι,new_reps,new_edges,e ao,ad,ar,ay,
     by rw [au,aq,a6],az,
     by rw [(o _).1,ab,h1_oLx0,r];simp;omega,
     by rw [(o _).2.2,ac],
     ?_,?_,?_,?_,?_,fun h => absurd h (List.cons_ne_nil a rest),?_,?_,?_⟩
   · intro i;dsimp only [new_reps]
     by_cases h0:i.val=0
     · simp only [h0,dite_true]
       have a7:(a :: rest)[i]=a:=by
         cases i with | mk iv hiv => simp only at h0;subst h0;rfl
       refine ⟨by rw [hι_eq,(o _).2.2,f.1,← q,h1_oLzq,a7],
         fun h => f.2.1 ((b _ _).2.2.mp h),
         (b _ _).1.mpr (h2_xsame _ n)⟩
     · simp only [h0,dite_false]
       have hr:=h2_reps ⟨i.val - 1,by simp at i ⊢;omega⟩
       have a7:(a :: rest)[i]=rest[(⟨i.val - 1,by simp at i ⊢;omega⟩:Fin rest.length)]:=by
         cases i with | mk iv hiv =>
           cases iv with
           | zero => exact absurd rfl h0
           | succ iv' => rfl
       exact ⟨by rw [(o _).2.2,hr.1,a7],
         fun h => hr.2.1 ((b _ _).2.2.mp h),
         (b _ _).1.mpr hr.2.2⟩
   · intro i j bd;dsimp only [new_reps]
     by_cases b9:i.val=0 <;> by_cases ba:j.val=0
     · exfalso;exact bd (Fin.ext (by omega))
     · simp only [b9,ba,dite_true,dite_false]
       intro a0;exact f.2.2.1 ⟨j.val - 1,by simp at j ⊢;omega⟩ ((b _ _).2.2.mp a0).symm
     · simp only [b9,ba,dite_false,dite_true]
       intro a0;exact f.2.2.1 ⟨i.val - 1,by simp at i ⊢;omega⟩ ((b _ _).2.2.mp a0)
     · simp only [b9,ba,dite_false]
       have b0:(⟨i.val - 1,by simp at i ⊢;omega⟩:Fin rest.length) ≠
           ⟨j.val - 1,by simp at j ⊢;omega⟩:=fun h =>
         bd (Fin.ext (by have:=congrArg Fin.val h;dsimp at this;omega))
       intro a0;exact h2_disj _ _ b0 ((b _ _).2.2.mp a0)
   · intro i;dsimp only [new_edges,new_reps]
     by_cases h0:i.val=0
     · simp only [h0,dite_true]
       have ak:x2 (ι2 0) = ι2 tail_rep.succ:=by
         have h:=h2_xpres 0 (by rw [h1_x0,q];exact k)
         rw [h1_x0,q] at h;exact h
       have a1:x' (e (ι2 0)) = ι tail_rep:=by
         rw [(m _).1,ak];rfl
       have al:x' (e (ι2 0))≠ e (ι2 0):=by
         rw [a1];intro heq;have be:tail_rep.succ=(0:Fin (d+1)) := ι2.injective (e.injective heq);exact Fin.succ_ne_zero tail_rep be
       refine ⟨al,by rw [a1],?_⟩
       by_cases hlt:0+1 < (a :: rest).length
       · simp only [hlt,dite_true]
         have a8 : ¬ (0+1 : ℕ)=0:=by omega
         simp only [a8,dite_false]
         have l:0 < rest.length:=by simp at hlt;omega
         have b1:(⟨0+1 - 1,by simp at hlt ⊢;omega⟩:Fin rest.length)=⟨0,l⟩ :=
           Fin.ext rfl
         rw [b1,h2_rep0 l]
       · simp only [hlt,dite_false]
         have b2:rest=[]:=List.eq_nil_of_length_eq_zero (by simp only [length_cons] at hlt;omega)
         rw [h2_nil b2]
     · simp only [h0,dite_false]
       have he:=h2_edges ⟨i.val - 1,by simp at i ⊢;omega⟩
       refine ⟨by rw [(m _).1];exact fun h => he.1 (e.injective h),
         by rw [(m _).1];exact (b _ _).2.2.mpr he.2.1,?_⟩
       by_cases hlt:i.val+1 < (a :: rest).length
       · have u:i.val - 1+1 < rest.length:=by simp at hlt ⊢;omega
         have b3 : ¬ i.val+1=0:=by omega
         simp only [hlt,b3,dite_true,dite_false];have h2:=he.2.2;simp only [u,dite_true] at h2
         have b4:(⟨i.val+1 - 1,by simp at hlt ⊢;omega⟩:Fin rest.length) =
             ⟨i.val - 1+1,u⟩:=Fin.ext (by dsimp only;omega)
         rw [b4];exact (b _ _).2.2.mpr h2
       · have u : ¬ i.val - 1+1 < rest.length:=by simp at hlt ⊢;omega
         simp only [hlt,dite_false];have h2:=he.2.2;simp only [u,dite_false] at h2;exact (b _ _).2.2.mpr h2
   · intro hne;dsimp only [new_reps];simp
   · intro _;dsimp only [new_edges]
     by_cases bc:rest.length=0
     · have h0:((a :: rest).length - 1 : ℕ)=0:=by simp [bc]
       simp only [h0,dite_true];rw [h2_nil (List.eq_nil_of_length_eq_zero bc)]
     · have b5 : ¬ ((a :: rest).length - 1 : ℕ)=0:=by simp only [length_cons];omega
       simp only [b5,dite_false]
       have l:0 < rest.length:=by omega
       have heq:(⟨(a :: rest).length - 1 - 1,by simp only [length_cons];omega⟩:Fin rest.length) =
           ⟨rest.length - 1,by omega⟩:=Fin.ext (by simp)
       rw [heq,h2_elast l]
   · intro v bg
     have h1:x1.SameCycle 0 v.succ:=(h1_xsame v ((SameCycle.trans ⟨1,by simp [q]⟩ bg))).1
     exact (b _ _).1.mpr (h2_xsame v.succ h1)
   · intro v hnv
     have h1:=h1_zother v (by rw [q];exact hnv)
     have h2:=h2_zother v.succ h1.2.1
     refine ⟨by rw [hι_eq,(o _).2.2,h2.1,h1.1],
       fun h => h2.2.1 ((b _ _).2.2.mp h),?_,fun w => ?_⟩
     · intro i;dsimp only [new_reps]
       by_cases h0:i.val=0
       · simp only [h0,dite_true];intro a0;have b6:=(b _ _).2.2.mp a0;have b7:=(h2.2.2.2 tail_rep.succ).mp b6.symm
         exact h1.2.2.1 (by rw [q];exact b7.symm)
       · simp only [h0,dite_false];intro a0;exact h2.2.2.1 _ ((b _ _).2.2.mp a0)
     · exact (b _ _).2.2.trans ((h2.2.2.2 w.succ).trans (h1.2.2.2.1 w))
   · intro v t
     have bf:v≠ p:=fun h => t (by rw [h,q])
     have am:x1 v.succ=(x v).succ:=h1_xne v bf
     have b8 : ¬ z1.SameCycle 0 (x1 v.succ):=by
       rw [am];exact (h1_zother (x v) (by rw [q];exact t)).2.1
     rw [hι_eq,hι_eq,(m _).1,h2_xpres v.succ b8,am]
private lemma _bM {d : ℕ} {x y z:Perm (Fin d)}
   (ag:x * y * z=1) (b8:Transitive x y z)
   (au:fullCycleType y={d})
   (tail_rep:Fin d) (cs:List ℕ) (tail_after : ℕ)
   (q : ∀ v ∈ cs,2≤ v) (r:cs≠ []→ 2≤ tail_after)
   (a5:oL z tail_rep+2 * cs.length=cs.sum+tail_after) :
   ∃ (x' y' z':Perm (Fin (d+2 * cs.length)))
     (ι : Fin d ↪ Fin (d+2 * cs.length))
     (new_reps new_edges:Fin cs.length→ Fin (d+2 * cs.length))
     (tail_end:Fin (d+2 * cs.length)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate cs.length 2 ∧
     fullCycleType y'={d+2 * cs.length} ∧
     fullCycleType z'+{oL z tail_rep}=fullCycleType z+(tail_after::ₘ(cs:Multiset ℕ)) ∧
     oL z' tail_end=tail_after ∧
     (∀ i:Fin cs.length,oL z' (new_reps i)=cs[i] ∧ ¬ z'.SameCycle tail_end (new_reps i)) ∧
     (∀ i j:Fin cs.length,i≠ j→ ¬ z'.SameCycle (new_reps i) (new_reps j)) ∧
     (∀ i:Fin cs.length,x' (new_edges i)≠ new_edges i ∧
       z'.SameCycle (new_reps i) (x' (new_edges i)) ∧
       (if hlt:i.val+1 < cs.length then z'.SameCycle (new_reps ⟨i.val+1,hlt⟩) (new_edges i)
        else z'.SameCycle tail_end (new_edges i))) ∧
     (∀ hne:0 < cs.length,z'.SameCycle (new_reps ⟨0,hne⟩) (ι tail_rep)) ∧
     (cs=[]→ tail_end = ι tail_rep) ∧
     (∀ v:Fin d,x' (ι v) = ι (x v)∧oL x' (ι v)=oL x v ∧
       (∀ w:Fin d,x'.SameCycle (ι v) (ι w)↔x.SameCycle v w)) ∧
     (∀ v:Fin d,¬ z.SameCycle tail_rep v →
       oL z' (ι v)=oL z v ∧ ¬ z'.SameCycle tail_end (ι v) ∧
       (∀ i:Fin cs.length,¬ z'.SameCycle (new_reps i) (ι v)) ∧
       (∀ w:Fin d,z'.SameCycle (ι v) (ι w)↔z.SameCycle v w)):=by
 induction cs generalizing d with
 | nil =>
   have hL:oL z tail_rep=tail_after:=by simpa using a5
   refine ⟨x,y,z,Function.Embedding.refl _,Fin.elim0,Fin.elim0,tail_rep,
     ag,b8,by simp,au,by simp [hL],hL,
     fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
     fun h => absurd h (by simp),fun _ => rfl,
     fun _ => ⟨rfl,rfl,fun _ => Iff.rfl⟩,
     fun v hnv => ⟨rfl,hnv,fun i => i.elim0,fun _ => Iff.rfl⟩⟩
 | cons a rest ih =>
   have av:2≤ a:=q a (mem_cons_self ..);have k : ∀ v ∈ rest,2≤ v:=fun v hv => q v (mem_cons_of_mem a hv);have a6:2≤ tail_after:=r (List.cons_ne_nil a rest)
   have af:2 * rest.length≤ rest.sum:=by
     have:=_ai k;omega
   set b:=oL z tail_rep+2 - a
   have aw:2≤ b:=by
     dsimp only [b];simp only [length_cons,sum_cons] at a5;omega
   have b9:b≤ oL z tail_rep:=by dsimp only [b];omega
   set p:=z tail_rep
   have a3:z.SameCycle tail_rep p:=⟨1,by simp [p]⟩
   have l:oL z p=oL z tail_rep:=(_b a3).symm
   have u:y.SameCycle p ((z ^ (b - 1)) p) :=
     _a6 au _ _
   rcases _bF ag b8 p b (by omega) (by rw [l];omega) u with
     ⟨x1,y1,z1,ι1,a1,b1,h1_mul,h1_tr,h1_ab,h1_xa,_,h1_fx,h1_fy,h1_fz,
       h1_nsab,h1_oLza,h1_oLzb,_,_,_,_,_,h1_zb,h1_xall,_,_,h1_zother⟩
   have ax:fullCycleType y1={d+2}:=by
     rw [_f au _,au] at h1_fy
     have h2:fullCycleType y1+{d}={d+2}+{d}:=by simpa [add_comm] using h1_fy
     exact add_right_cancel h2
   have s:oL z1 b1=a:=by rw [h1_oLzb,l];dsimp only [b];omega
   have o:z1.SameCycle b1 (ι1 tail_rep):=by
     have a7:(z ^ (oL z p - 1)) p=tail_rep:=by
       have h1:(z ^ oL z tail_rep) tail_rep=tail_rep:=(_A z tail_rep).1;have hpos:0 < oL z tail_rep:=_aF z tail_rep
       calc (z ^ (oL z p - 1)) p=(z ^ (oL z tail_rep - 1)) (z tail_rep):=by rw [l]
         _=(z ^ ((oL z tail_rep - 1)+1)) tail_rep:=by rw [pow_succ,Perm.mul_apply]
         _=tail_rep:=by rw [show oL z tail_rep - 1+1=oL z tail_rep by omega,h1]
     rw [← a7]
     exact h1_zb (oL z p - 1) (by rw [l];omega) (by rw [l];have:=_aF z tail_rep;omega)
   have ah:oL z1 a1+2 * rest.length=rest.sum+tail_after:=by
     rw [h1_oLza];dsimp only [b];simp only [length_cons,sum_cons] at a5;omega
   rcases ih h1_mul h1_tr ax a1 k (fun _ => a6) ah with
     ⟨x2,y2,z2,ι2,ak,ab,al,ac,am,an,ao,a4,ad,
       h2_reps,h2_disj,h2_edges,h2_rep0,h2_nil,h2_xall,h2_zother⟩
   have a8:d+2+2 * rest.length=d+2 * (a :: rest).length:=by simp;omega
   rcases _z a8 ac am with
     ⟨ae,ap,aq,ar,as,m,f,n⟩
   set e:=finCongr a8;set x':=e.permCongr x2;set y':=e.permCongr y2;set z':=e.permCongr z2;let ι : Fin d ↪ Fin (d+2 * (a :: rest).length):=(ι1.trans ι2).trans e.toEmbedding;have hι_eq : ∀ v:Fin d,ι v=e (ι2 (ι1 v)):=fun _ => rfl
   let new_reps:Fin (a :: rest).length→ Fin (d+2 * (a :: rest).length):=fun i =>
     if h0:i.val=0 then e (ι2 b1)
     else e (ak ⟨i.val - 1,by simp at i ⊢;omega⟩)
   let new_edges:Fin (a :: rest).length→ Fin (d+2 * (a :: rest).length):=fun i =>
     if h0:i.val=0 then e (ι2 a1)
     else e (ab ⟨i.val - 1,by simp at i ⊢;omega⟩)
   have ay:fullCycleType x'=fullCycleType x+Multiset.replicate (a :: rest).length 2:=by
     rw [aq,an,h1_fx,length_cons,replicate_succ 2 rest.length,
       ← _a];ac_rfl
   have az:fullCycleType z'+{oL z tail_rep} =
       fullCycleType z+(tail_after::ₘ((a :: rest:List ℕ):Multiset ℕ)):=by
     rw [as];rw [h1_oLza] at a4
     rw [l,show oL z tail_rep+2 - b=a by dsimp only [b];omega] at h1_fz
     have hp:({b,a}:Multiset ℕ)={b}+{a}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     rw [hp] at h1_fz
     have h1:fullCycleType z2+{b}+{oL z tail_rep} =
         fullCycleType z1+(tail_after::ₘ(rest:Multiset ℕ))+{oL z tail_rep} :=
       congrArg (· + {oL z tail_rep}) a4
     have h2:fullCycleType z1+(tail_after::ₘ(rest:Multiset ℕ))+{oL z tail_rep} =
         (fullCycleType z1+{oL z tail_rep})+(tail_after::ₘ(rest:Multiset ℕ)):=by ac_rfl
     rw [h2,h1_fz] at h1
     have ai:tail_after::ₘ((a :: rest:List ℕ):Multiset ℕ) =
         (tail_after::ₘ(rest:Multiset ℕ))+{a}:=by
       rw [_a0,← _a,← _a,
         ← _a];ac_rfl
     rw [ai]
     have h3:(fullCycleType z2+{oL z tail_rep})+{b} =
         (fullCycleType z+((tail_after::ₘ(rest:Multiset ℕ))+{a}))+{b}:=by
       calc (fullCycleType z2+{oL z tail_rep})+{b}
           = fullCycleType z2+{b}+{oL z tail_rep}:=by ac_rfl
         _=fullCycleType z+({b}+{a})+(tail_after::ₘ(rest:Multiset ℕ)):=h1
         _=(fullCycleType z+((tail_after::ₘ(rest:Multiset ℕ))+{a}))+{b}:=by ac_rfl
     exact add_right_cancel h3
   have g:=h2_zother b1 h1_nsab
   refine ⟨x',y',z',ι,new_reps,new_edges,e al,ae,ap,ay,
     by rw [ar,ao,a8],az,by rw [(n _).2.2,ad],
     ?_,?_,?_,?_,fun h => absurd h (List.cons_ne_nil a rest),?_,?_⟩
   · intro i;dsimp only [new_reps]
     by_cases h0:i.val=0
     · simp only [h0,dite_true]
       have a9:(a :: rest)[i]=a:=by
         cases i with | mk iv hiv => simp only at h0;subst h0;rfl
       exact ⟨by rw [(n _).2.2,g.1,s,a9],
         fun h => g.2.1 ((f _ _).2.2.mp h)⟩
     · simp only [h0,dite_false]
       have hr:=h2_reps ⟨i.val - 1,by simp at i ⊢;omega⟩
       have a9:(a :: rest)[i]=rest[(⟨i.val - 1,by simp at i ⊢;omega⟩:Fin rest.length)]:=by
         cases i with | mk iv hiv =>
           cases iv with
           | zero => exact absurd rfl h0
           | succ iv' => rfl
       exact ⟨by rw [(n _).2.2,hr.1,a9],
         fun h => hr.2 ((f _ _).2.2.mp h)⟩
   · intro i j ba;dsimp only [new_reps]
     by_cases b6:i.val=0 <;> by_cases b7:j.val=0
     · exfalso;exact ba (Fin.ext (by omega))
     · simp only [b6,b7,dite_true,dite_false]
       intro a2;exact g.2.2.1 ⟨j.val - 1,by simp at j ⊢;omega⟩ ((f _ _).2.2.mp a2).symm
     · simp only [b6,b7,dite_false,dite_true]
       intro a2;exact g.2.2.1 ⟨i.val - 1,by simp at i ⊢;omega⟩ ((f _ _).2.2.mp a2)
     · simp only [b6,b7,dite_false]
       have b0:(⟨i.val - 1,by simp at i ⊢;omega⟩:Fin rest.length) ≠
           ⟨j.val - 1,by simp at j ⊢;omega⟩:=fun h =>
         ba (Fin.ext (by have:=congrArg Fin.val h;dsimp at this;omega))
       intro a2;exact h2_disj _ _ b0 ((f _ _).2.2.mp a2)
   · intro i;dsimp only [new_edges,new_reps]
     by_cases h0:i.val=0
     · simp only [h0,dite_true]
       have aj:x' (e (ι2 a1))=e (ι2 b1):=by
         rw [(m _).1,(h2_xall a1).1,h1_xa]
       refine ⟨by rw [aj];exact fun h => h1_ab.symm (ι2.injective (e.injective h)),
         by rw [aj],?_⟩
       by_cases hlt:0+1 < (a :: rest).length
       · simp only [hlt,dite_true]
         have aa : ¬ (0+1 : ℕ)=0:=by omega
         simp only [aa,dite_false]
         have t:0 < rest.length:=by simp at hlt;omega
         have b2:(⟨0+1 - 1,by simp at hlt ⊢;omega⟩:Fin rest.length)=⟨0,t⟩ :=
           Fin.ext rfl
         rw [b2];exact (f _ _).2.2.mpr (h2_rep0 t)
       · simp only [hlt,dite_false]
         have b3:rest=[]:=List.eq_nil_of_length_eq_zero (by simp only [length_cons] at hlt;omega)
         rw [h2_nil b3]
     · simp only [h0,dite_false]
       have he:=h2_edges ⟨i.val - 1,by simp at i ⊢;omega⟩
       refine ⟨by rw [(m _).1];exact fun h => he.1 (e.injective h),
         by rw [(m _).1];exact (f _ _).2.2.mpr he.2.1,?_⟩
       by_cases hlt:i.val+1 < (a :: rest).length
       · have a0:i.val - 1+1 < rest.length:=by simp at hlt ⊢;omega
         have aa : ¬ i.val+1=0:=by omega
         simp only [hlt,aa,dite_true,dite_false];have h2:=he.2.2;simp only [a0,dite_true] at h2
         have b4:(⟨i.val+1 - 1,by simp at hlt ⊢;omega⟩:Fin rest.length) =
             ⟨i.val - 1+1,a0⟩:=Fin.ext (by dsimp only;omega)
         rw [b4];exact (f _ _).2.2.mpr h2
       · have a0 : ¬ i.val - 1+1 < rest.length:=by simp at hlt ⊢;omega
         simp only [hlt,dite_false];have h2:=he.2.2;simp only [a0,dite_false] at h2;exact (f _ _).2.2.mpr h2
   · intro _;dsimp only [new_reps];simp only [dite_true];exact (f _ _).2.2.mpr ((g.2.2.2 (ι1 tail_rep)).mpr o)
   · intro v
     exact ⟨by rw [hι_eq,hι_eq,(m _).1,(h2_xall _).1,(h1_xall v).1],
       by rw [hι_eq,(n _).1,(h2_xall _).2.1,(h1_xall v).2.1],
       fun w => (f _ _).1.trans (((h2_xall _).2.2 _).trans ((h1_xall v).2.2 w))⟩
   · intro v hnv;have h1:=h1_zother v (fun h => hnv (a3.trans h));have h2:=h2_zother (ι1 v) h1.1
     refine ⟨by rw [hι_eq,(n _).2.2,h2.1,h1.2.2.1],
       fun h => h2.2.1 ((f _ _).2.2.mp h),?_,fun w => ?_⟩
     · intro i;dsimp only [new_reps]
       by_cases h0:i.val=0
       · simp only [h0,dite_true];intro a2;have b5:=(f _ _).2.2.mp a2;exact h1.2.1 ((g.2.2.2 (ι1 v)).mp b5)
       · simp only [h0,dite_false];intro a2;exact h2.2.2.1 _ ((f _ _).2.2.mp a2)
     · exact (f _ _).2.2.trans ((h2.2.2.2 (ι1 w)).trans (h1.2.2.2 w))
private lemma _be {d m r W_cur f_cur : ℕ}
   {x y z:Perm (Fin d)} (be:x * y * z=1) (bv:Transitive x y z)
   (hr1:1≤ r) (hrm:r≤ m)
   (lens:Fin m→ ℕ) (reps:Fin m→ Fin d)
   (bw:fullCycleType z=Finset.univ.val.map lens)
   (a4 : ∀ i:Fin m,oL z (reps i)=lens i)
   (a0 : ∀ i j:Fin m,i≠ j→ ¬ z.SameCycle (reps i) (reps j))
   (ab : ∀ i:Fin m,oL y (reps i)=W_cur∧y.SameCycle (reps ⟨0,by omega⟩) (reps i))
   (f_anchor:Fin d) (as:oL x f_anchor=f_cur)
   (f_ok:Fin m→ Prop) (f_reps:Fin m→ Fin d)
   (ac : ∀ i:Fin m,f_ok i→ x.SameCycle f_anchor (f_reps i)∧z.SameCycle (reps i) (f_reps i))
   (edges:Fin (r - 1)→ Fin d)
   (al : ∀ e:Fin (r - 1),x (edges e)≠ edges e ∧
     z.SameCycle (reps ⟨e.val+1,by omega⟩) (edges e) ∧
     z.SameCycle (reps ⟨e.val,by omega⟩) (x (edges e)))
   (ws:Fin (r - 1)→ ℕ) (n : ℕ) (hn:n≤ r - 1) :
   let tot := ∑ j:Fin (r - 1),if j.val < n then ws j else 0
   let lens':Fin m→ ℕ := fun i => lens i +
     (if h1:0 < i.val∧i.val≤ n then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < n then ws ⟨i.val,by omega⟩ else 0)
   ∃ (x' y' z':Perm (Fin (d+2 * tot)))
     (reps':Fin m→ Fin (d+2 * tot))
     (f_anchor':Fin (d+2 * tot))
     (f_reps':Fin m→ Fin (d+2 * tot))
     (edges':Fin (r - 1)→ Fin (d+2 * tot)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate tot 2 ∧
     fullCycleType y'=fullCycleType y+Multiset.replicate tot 2 ∧
     fullCycleType z'=Finset.univ.val.map lens' ∧
     (∀ i:Fin m,oL z' (reps' i)=lens' i) ∧
     (∀ i j:Fin m,i≠ j→ ¬ z'.SameCycle (reps' i) (reps' j)) ∧
     (∀ i:Fin m,oL y' (reps' i)=W_cur∧y'.SameCycle (reps' ⟨0,by omega⟩) (reps' i)) ∧
     oL x' f_anchor'=f_cur ∧
     (∀ i:Fin m,f_ok i→ x'.SameCycle f_anchor' (f_reps' i)∧z'.SameCycle (reps' i) (f_reps' i)) ∧
     (∀ e:Fin (r - 1),n≤ e.val→ x' (edges' e)≠ edges' e ∧
       z'.SameCycle (reps' ⟨e.val+1,by omega⟩) (edges' e) ∧
       z'.SameCycle (reps' ⟨e.val,by omega⟩) (x' (edges' e))):=by
 induction n with
 | zero =>
   dsimp only
   have bf:(∑ j:Fin (r - 1),if j.val < 0 then ws j else 0)=0:=by simp
   have ah:(fun i:Fin m => lens i +
       (if h1:0 < i.val∧i.val≤ 0 then ws ⟨i.val - 1,by omega⟩ else 0) +
       (if h2:i.val < 0 then ws ⟨i.val,by omega⟩ else 0))=lens:=by
     funext i
     have ha : ¬ (0 < i.val∧i.val≤ 0):=by omega
     have hb : ¬ i.val < 0:=by omega
     simp only [ha,hb,dite_false,add_zero]
   rw [bf,ah]
   exact ⟨x,y,z,reps,f_anchor,f_reps,edges,be,bv,by simp,by simp,bw,
     fun i => by rw [a4 i];exact (congrFun ah i).symm,
     a0,ab,as,ac,fun e _ => al e⟩
 | succ n ih =>
   dsimp only at ih ⊢;let w := ∑ j:Fin (r - 1),if j.val < n then ws j else 0
   let a:Fin m→ ℕ := fun i => lens i +
     (if h1:0 < i.val∧i.val≤ n then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < n then ws ⟨i.val,by omega⟩ else 0)
   rcases ih (by omega) with
     ⟨xn,yn,zn,b,aa,s,v,b1,bo,bp,bq,br,
       hrepsn_oL,hrepsn_disj,hrepsn_y,hfan_oL,hfrepsn,hedgesn⟩
   let en:Fin (r - 1):=⟨n,by omega⟩
   let i0:Fin m:=⟨n,by omega⟩
   let i1:Fin m:=⟨n+1,by omega⟩
   let u:=v en;let t:=ws en;have he:=hedgesn en (le_refl n)
   have au:i0≠ i1:=fun h => by have:=congrArg Fin.val h;dsimp [i0,i1] at this;omega
   have ad : ¬ zn.SameCycle u (xn u):=fun h =>
     hrepsn_disj i1 i0 au.symm (he.2.1.trans (h.trans he.2.2.symm))
   rcases _bn b1 bo u he.1 ad t with
     ⟨x1,y1,z1,ι1,ak,aq,b2,b3,b4,a8,p,bs,bd,
       h1_yall,h1_xfmap,h1_xdiff,h1_xother,h1_zu,h1_zxu,h1_zother⟩
   have q:(∑ j:Fin (r - 1),if j.val < n+1 then ws j else 0)=w+t:=by
     dsimp only [w,t,en]
     have am : ∀ j:Fin (r - 1),
         (if j.val < n+1 then ws j else 0) =
           (if j.val < n then ws j else 0)+(if j=⟨n,by omega⟩ then ws j else 0):=by
       intro j
       by_cases bc:j.val < n
       · have bg:j.val < n+1:=by omega
         have bx:j≠ ⟨n,by omega⟩:=fun h => by rw [h] at bc;exact lt_irrefl _ bc
         simp [bc,bg,bx]
       · by_cases bm:j=⟨n,by omega⟩
         · rw [bm];simp
         · have bh : ¬ j.val < n+1:=by
             intro h;apply bm;ext;dsimp;omega
           simp [bc,bh,bm]
     simp_rw [am,sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true]
   have av:d+2 * w+2 * t=d+2 * (∑ j:Fin (r - 1),if j.val < n+1 then ws j else 0):=by
     rw [q];omega
   rcases _z av aq b2 with
     ⟨ar,b5,b6,b7,b8,a9,g,a3⟩
   set e:=finCongr av;set x':=e.permCongr x1;set y':=e.permCongr y1;set z':=e.permCongr z1
   let lens':Fin m→ ℕ := fun i => lens i +
     (if h1:0 < i.val∧i.val≤ n+1 then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < n+1 then ws ⟨i.val,by omega⟩ else 0)
   have k:lens'=Function.update (Function.update a i1 (a i1+t)) i0 (a i0+t):=by
     funext i
     by_cases l:i=i0
     · subst l;rw [Function.update_self];dsimp only [lens',a,i0,t,en]
       by_cases hn0:0 < n
       · have h1:0 < n∧n≤ n+1:=by omega
         have h2:0 < n∧n≤ n:=by omega
         have h3:n < n+1:=by omega
         have h4 : ¬ n < n:=by omega
         simp only [h1,h2,h3,h4,dite_true,dite_false];omega
       · have h1 : ¬ (0 < n∧n≤ n+1):=by omega
         have h2 : ¬ (0 < n∧n≤ n):=by omega
         have h3:n < n+1:=by omega
         have h4 : ¬ n < n:=by omega
         simp only [h1,h2,h3,h4,dite_true,dite_false,add_zero]
     · rw [Function.update_of_ne l]
       by_cases o:i=i1
       · subst o;rw [Function.update_self];dsimp only [lens',a,i1,t,en]
         have h1:0 < n+1∧n+1≤ n+1:=by omega
         have h2 : ¬ (0 < n+1∧n+1≤ n):=by omega
         have h3 : ¬ n+1 < n+1:=by omega
         have h4 : ¬ n+1 < n:=by omega
         rw [dif_pos h1,dif_neg h2,dif_neg h3,dif_neg h4,add_zero,add_zero,add_zero]
         have ae:(⟨n+1 - 1,by omega⟩:Fin (r - 1))=⟨n,by omega⟩:=Fin.ext (by dsimp only;omega)
         rw [ae]
       · rw [Function.update_of_ne o];dsimp only [lens',a];have bt:i.val≠ n:=fun h => l (Fin.ext h);have bi:i.val≠ n+1:=fun h => o (Fin.ext h)
         have b9:(0 < i.val∧i.val≤ n+1)↔(0 < i.val∧i.val≤ n):=by omega
         have ba:(i.val < n+1)↔(i.val < n):=by omega
         by_cases h1:0 < i.val∧i.val≤ n <;> by_cases h2:i.val < n
         · rw [dif_pos h1,dif_pos (b9.mpr h1),dif_pos h2,dif_pos (ba.mpr h2)]
         · rw [dif_pos h1,dif_pos (b9.mpr h1),dif_neg h2,dif_neg (mt ba.mp h2)]
         · rw [dif_neg h1,dif_neg (mt b9.mp h1),dif_pos h2,dif_pos (ba.mpr h2)]
         · rw [dif_neg h1,dif_neg (mt b9.mp h1),dif_neg h2,dif_neg (mt ba.mp h2)]
   have ai:oL zn u=a i1:=by rw [← _b he.2.1,hrepsn_oL i1]
   have a5:oL zn (xn u)=a i0:=by rw [← _b he.2.2,hrepsn_oL i0]
   have bj:fullCycleType z'=Finset.univ.val.map lens':=by
     rw [b8];rw [ai,a5,br] at a8;have bz:=_a5 a i1 (a i1+t);have bk:=_a5 (Function.update a i1 (a i1+t)) i0 (a i0+t);rw [Function.update_of_ne au] at bk;rw [← k] at bk
     have an:({a i1,a i0}:Multiset ℕ)={a i1}+{a i0}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     have ao:({a i1+t,a i0+t}:Multiset ℕ)={a i1+t}+{a i0+t}:=by
       rw [insert_eq_cons,← _a];ac_rfl
     rw [an,ao] at a8
     have aw:Finset.univ.val.map lens'+({a i1}+{a i0}) =
         Finset.univ.val.map a+({a i1+t}+{a i0+t}):=by
       have a6:Finset.univ.val.map lens'+{a i0}+{a i1} =
           (Finset.univ.val.map (Function.update a i1 (a i1+t))+{a i1})+{a i0+t}:=by
         rw [bk];ac_rfl
       rw [bz] at a6
       calc Finset.univ.val.map lens'+({a i1}+{a i0})
           = Finset.univ.val.map lens'+{a i0}+{a i1}:=by ac_rfl
         _=Finset.univ.val.map a+{a i1+t}+{a i0+t}:=a6
         _=Finset.univ.val.map a+({a i1+t}+{a i0+t}):=by ac_rfl
     exact add_right_cancel (a8.trans aw.symm)
   have f : ∀ v1 v2:Fin (d+2 * w),zn.SameCycle v1 v2→ z1.SameCycle (ι1 v1) (ι1 v2):=by
     intro v1 v2 hv
     by_cases h1:zn.SameCycle u v1
     · exact (h1_zu v1 h1).1.symm.trans (h1_zu v2 (h1.trans hv)).1
     · by_cases h2:zn.SameCycle (xn u) v1
       · exact (h1_zxu v1 h2).1.symm.trans (h1_zxu v2 (h2.trans hv)).1
       · exact ((h1_zother v1 h1 h2).2.2.2 v2).mpr hv
   let bl:Fin (d+2 * w+2 * t):=if xn.SameCycle u aa then ak aa else ι1 aa
   let a7:Fin m→ Fin (d+2 * w+2 * t):=fun i =>
     if xn.SameCycle u aa then ak (s i) else ι1 (s i)
   refine ⟨x',y',z',fun i => e (ι1 (b i)),e bl,fun i => e (a7 i),
     fun ej => e (ι1 (v ej)),ar,b5,
     by rw [b6,b3,bp,q,replicate_add];dsimp only [w];ac_rfl,
     by rw [b7,b4,bq,q,replicate_add];dsimp only [w];ac_rfl,
     bj,?_,?_,?_,?_,?_,?_⟩
   · intro i;change oL z' (e (ι1 (b i)))=lens' i;rw [(a3 _).2.2,k]
     by_cases l:i=i0
     · subst l;rw [Function.update_self,(h1_zxu _ he.2.2.symm).2,a5]
     · rw [Function.update_of_ne l]
       by_cases o:i=i1
       · subst o;rw [Function.update_self,(h1_zu _ he.2.1.symm).2,ai]
       · rw [Function.update_of_ne o]
         have a1 : ¬ zn.SameCycle u (b i):=fun h =>
           hrepsn_disj i1 i (Ne.symm o) (he.2.1.trans h)
         have a2 : ¬ zn.SameCycle (xn u) (b i):=fun h =>
           hrepsn_disj i0 i (Ne.symm l) (he.2.2.trans h)
         rw [(h1_zother _ a1 a2).2.2.1,hrepsn_oL i]
   · intro i j bn hsc;have ap:=(g _ _).2.2.mp hsc
     by_cases o:i=i1
     · subst o;have ax:=(h1_zu _ he.2.1.symm).1.trans ap
       by_cases az:j=i0
       · subst az;exact p (ax.trans (h1_zxu _ he.2.2.symm).1.symm)
       · have a1 : ¬ zn.SameCycle u (b j):=fun h =>
           hrepsn_disj i1 j bn (he.2.1.trans h)
         have a2 : ¬ zn.SameCycle (xn u) (b j):=fun h =>
           hrepsn_disj i0 j (Ne.symm az) (he.2.2.trans h)
         exact (h1_zother _ a1 a2).1 ax
     · by_cases l:i=i0
       · subst l;have aj:=(h1_zxu _ he.2.2.symm).1.trans ap
         by_cases b0:j=i1
         · subst b0;exact p ((h1_zu _ he.2.1.symm).1.trans aj.symm)
         · have a1 : ¬ zn.SameCycle u (b j):=fun h =>
             hrepsn_disj i1 j (Ne.symm b0) (he.2.1.trans h)
           have a2 : ¬ zn.SameCycle (xn u) (b j):=fun h =>
             hrepsn_disj i0 j bn (he.2.2.trans h)
           exact (h1_zother _ a1 a2).2.1 aj
       · have a1 : ¬ zn.SameCycle u (b i):=fun h =>
           hrepsn_disj i1 i (Ne.symm o) (he.2.1.trans h)
         have a2 : ¬ zn.SameCycle (xn u) (b i):=fun h =>
           hrepsn_disj i0 i (Ne.symm l) (he.2.2.trans h)
         exact hrepsn_disj i j bn (((h1_zother _ a1 a2).2.2.2 (b j)).mp ap)
   · intro i
     exact ⟨by rw [(a3 _).2.1,(h1_yall _).1,(hrepsn_y i).1],
       (g _ _).2.1.mpr (((h1_yall _).2 _).mpr (hrepsn_y i).2)⟩
   · dsimp only [bl]
     by_cases hsc:xn.SameCycle u aa
     · simp only [hsc,ite_true];rw [(a3 _).1,(h1_xfmap aa hsc).1,_b hsc,hfan_oL]
     · simp only [hsc,ite_false];rw [(a3 _).1,(h1_xdiff aa hsc).2.1,hfan_oL]
   · intro i c1;have bb:=hfrepsn i c1;dsimp only [bl,a7]
     by_cases hsc:xn.SameCycle u aa
     · simp only [hsc,ite_true];have c0:=h1_xfmap aa hsc;have bu:=h1_xfmap (s i) (hsc.trans bb.1)
       exact ⟨(g _ _).1.mpr (c0.2.1.symm.trans bu.2.1),
         (g _ _).2.2.mpr ((f _ _ bb.2).trans bu.2.2)⟩
     · simp only [hsc,ite_false]
       exact ⟨(g _ _).1.mpr (((h1_xdiff aa hsc).2.2 (s i)).mpr bb.1),
         (g _ _).2.2.mpr (f _ _ bb.2)⟩
   · intro ej hej
     have af:=hedgesn ej (by omega)
     have ay:v ej≠ u:=fun h => by
       have hsc:zn.SameCycle (b i1) (b ⟨ej.val+1,by omega⟩) :=
         he.2.1.trans (by dsimp only [u] at h;rw [← h];exact af.2.1.symm)
       have ag:i1≠ ⟨ej.val+1,by omega⟩:=fun hidx => by
         have:=congrArg Fin.val hidx;dsimp [i1] at this;omega
       exact hrepsn_disj _ _ ag hsc
     have ho:=h1_xother (v ej) ay
     refine ⟨by rw [(a9 _).1];exact fun h => ho.2 af.1 (e.injective h),
       (g _ _).2.2.mpr (f _ _ af.2.1),
       by rw [(a9 _).1];exact (g _ _).2.2.mpr ((f _ _ af.2.2).trans ho.1)⟩
private lemma _bO {d m W_cur f_cur : ℕ}
   {x y z:Perm (Fin d)} (al:x * y * z=1) (b0:Transitive x y z)
   (hm:1≤ m) (lens:Fin m→ ℕ) (reps:Fin m→ Fin d)
   (b1:fullCycleType z=Finset.univ.val.map lens)
   (s : ∀ i:Fin m,oL z (reps i)=lens i)
   (o : ∀ i j:Fin m,i≠ j→ ¬ z.SameCycle (reps i) (reps j))
   (a0 : ∀ i:Fin m,oL y (reps i)=W_cur∧y.SameCycle (reps ⟨0,by omega⟩) (reps i))
   (f_anchor:Fin d) (aa:oL x f_anchor=f_cur)
   (f_ok:Fin m→ Prop) (f_reps:Fin m→ Fin d)
   (a1 : ∀ i:Fin m,f_ok i→ x.SameCycle f_anchor (f_reps i)∧z.SameCycle (reps i) (f_reps i))
   (u2_p:Fin m→ ℕ) (n : ℕ) (hn:n≤ m) :
   let tot := ∑ j:Fin m,if j.val < n then u2_p j else 0;let lens':Fin m→ ℕ := fun i => lens i+if i.val < n then 2 * u2_p i else 0
   ∃ (x' y' z':Perm (Fin (d+2 * tot)))
     (reps':Fin m→ Fin (d+2 * tot))
     (f_anchor':Fin (d+2 * tot))
     (f_reps':Fin m→ Fin (d+2 * tot)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate tot 2 ∧
     fullCycleType y'+{W_cur}=fullCycleType y+{W_cur+tot}+Multiset.replicate tot 1 ∧
     fullCycleType z'=Finset.univ.val.map lens' ∧
     (∀ i:Fin m,oL z' (reps' i)=lens' i) ∧
     (∀ i j:Fin m,i≠ j→ ¬ z'.SameCycle (reps' i) (reps' j)) ∧
     (∀ i:Fin m,oL y' (reps' i)=W_cur+tot∧y'.SameCycle (reps' ⟨0,by omega⟩) (reps' i)) ∧
     oL x' f_anchor'=f_cur ∧
     (∀ i:Fin m,f_ok i→ x'.SameCycle f_anchor' (f_reps' i)∧z'.SameCycle (reps' i) (f_reps' i)):=by
 induction n with
 | zero =>
   dsimp only
   have am:(∑ j:Fin m,if j.val < 0 then u2_p j else 0)=0:=by simp
   have a2:(fun i:Fin m => lens i+if i.val < 0 then 2 * u2_p i else 0)=lens:=by
     funext i;simp
   rw [am,a2]
   exact ⟨x,y,z,reps,f_anchor,f_reps,al,b0,by simp,by simp,b1,
     fun i => by rw [s i];exact (congrFun a2 i).symm,
     o,fun i => by simpa using a0 i,aa,a1⟩
 | succ n ih =>
   dsimp only at ih ⊢;let a := ∑ j:Fin m,if j.val < n then u2_p j else 0;let f:Fin m→ ℕ := fun i => lens i+if i.val < n then 2 * u2_p i else 0
   rcases ih (by omega) with
     ⟨xn,yn,zn,l,ar,a7,ad,as,au,av,aw,
       hrepsn_oL,hrepsn_disj,hrepsn_y,hfan_oL,hfrepsn⟩
   let k:Fin m:=⟨n,by omega⟩
   let p:=l k;let mm:=u2_p k
   rcases _ap ad as p mm with
     ⟨x1,y1,z1,ι1,a8,ae,af,a3,a4,_,_,q,
       h1_ysame,_,h1_zsame,h1_zother⟩
   have b:(∑ j:Fin m,if j.val < n+1 then u2_p j else 0)=a+mm:=by
     dsimp only [a,mm,k]
     have a5 : ∀ j:Fin m,
         (if j.val < n+1 then u2_p j else 0) =
           (if j.val < n then u2_p j else 0)+(if j=⟨n,by omega⟩ then u2_p j else 0):=by
       intro j
       by_cases ak:j.val < n
       · have an:j.val < n+1:=by omega
         have ax:j≠ ⟨n,by omega⟩:=fun h => by rw [h] at ak;exact lt_irrefl _ ak
         simp [ak,an,ax]
       · by_cases heq:j=⟨n,by omega⟩
         · rw [heq];simp
         · have ao : ¬ j.val < n+1:=fun h => heq (Fin.ext (by dsimp;omega))
           simp [ak,ao,heq]
     simp_rw [a5,sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true]
   have ab:d+2 * a+2 * mm=d+2 * (∑ j:Fin m,if j.val < n+1 then u2_p j else 0):=by
     rw [b];omega
   rcases _z ab a8 ae with
     ⟨a9,ag,ah,ai,aj,_,r,w⟩
   set e:=finCongr ab;set x':=e.permCongr x1;set y':=e.permCongr y1;set z':=e.permCongr z1;let lens':Fin m→ ℕ := fun i => lens i+if i.val < n+1 then 2 * u2_p i else 0
   have g:lens'=Function.update f k (f k+2 * mm):=by
     funext i
     by_cases hi:i=k
     · subst hi;rw [Function.update_self];dsimp only [lens',f,k,mm]
       have h1:n < n+1:=by omega
       have h2 : ¬ n < n:=by omega
       rw [if_pos h1,if_neg h2,add_zero]
     · rw [Function.update_of_ne hi];dsimp only [lens',f];have ax:i.val≠ n:=fun h => hi (Fin.ext h)
       have heq:(i.val < n+1)↔(i.val < n):=by omega
       by_cases h1:i.val < n
       · rw [if_pos h1,if_pos (heq.mpr h1)]
       · rw [if_neg h1,if_neg (mt heq.mp h1)]
   have t:oL yn p=W_cur+a:=(hrepsn_y k).1;have u:oL zn p=f k:=hrepsn_oL k
   have ac:fullCycleType y'+{W_cur} =
       fullCycleType y+{W_cur+(a+mm)}+Multiset.replicate (a+mm) 1:=by
     rw [ai];rw [t] at a3
     have h1:fullCycleType y1+{W_cur+a}+{W_cur} =
         fullCycleType yn+{W_cur+a+mm}+Multiset.replicate mm 1+{W_cur} :=
       congrArg (· + {W_cur}) a3
     have h2:fullCycleType yn+{W_cur+a+mm}+Multiset.replicate mm 1+{W_cur} =
         (fullCycleType yn+{W_cur})+{W_cur+(a+mm)}+Multiset.replicate mm 1:=by
       rw [Nat.add_assoc];ac_rfl
     rw [h2,av] at h1
     have h3:(fullCycleType y1+{W_cur})+{W_cur+a} =
         (fullCycleType y+{W_cur+(a+mm)}+Multiset.replicate (a+mm) 1)+{W_cur+a}:=by
       rw [replicate_add]
       calc (fullCycleType y1+{W_cur})+{W_cur+a}
           = fullCycleType y1+{W_cur+a}+{W_cur}:=by ac_rfl
         _=fullCycleType y+{W_cur+a}+Multiset.replicate a 1 +
               {W_cur+(a+mm)}+Multiset.replicate mm 1:=h1
         _=(fullCycleType y+{W_cur+(a+mm)} +
               (Multiset.replicate a 1+Multiset.replicate mm 1))+{W_cur+a}:=by ac_rfl
     exact add_right_cancel h3
   have ap:fullCycleType z'=Finset.univ.val.map lens':=by
     rw [aj];rw [u,aw] at a4;have hu:=_a5 f k (f k+2 * mm);rw [← g] at hu;exact add_right_cancel (a4.trans hu.symm)
   have v : ∀ i:Fin m,yn.SameCycle p (l i):=fun i =>
     (hrepsn_y k).2.symm.trans (hrepsn_y i).2
   refine ⟨x',y',z',fun i => e (ι1 (l i)),e (ι1 ar),fun i => e (ι1 (a7 i)),
     a9,ag,
     by rw [ah,af,au,b,replicate_add];dsimp only [a];ac_rfl,
     by rw [← b] at ac;exact ac,
     ap,?_,?_,?_,?_,?_⟩
   · intro i;change oL z' (e (ι1 (l i)))=lens' i;rw [(w _).2.2,g]
     by_cases hi:i=k
     · subst hi;rw [Function.update_self,(h1_zsame p (SameCycle.refl _ _)).2,u]
     · rw [Function.update_of_ne hi,(h1_zother _ (hrepsn_disj k i (Ne.symm hi))).2.1,hrepsn_oL i]
   · intro i j az b3;have a6:=(r _ _).2.2.mp b3
     by_cases hi:i=k
     · subst hi;exact (h1_zother _ (hrepsn_disj k j az)).1 a6
     · by_cases hj:j=k
       · subst hj;exact (h1_zother _ (hrepsn_disj k i (Ne.symm hi))).1 a6.symm
       · exact hrepsn_disj i j az (((h1_zother _ (hrepsn_disj k i (Ne.symm hi))).2.2 _).mp a6)
   · intro i;have ay:=h1_ysame (l i) (v i)
     have b2:=h1_ysame (l ⟨0,by omega⟩) (v ⟨0,by omega⟩)
     exact ⟨by rw [(w _).2.1,ay.2,t,b];dsimp only [a];omega,
       (r _ _).2.1.mpr (b2.1.symm.trans ay.1)⟩
   · rw [(w _).1,(q ar).2.1,hfan_oL]
   · intro i b4;have aq:=hfrepsn i b4;refine ⟨(r _ _).1.mpr (((q ar).2.2 _).mpr aq.1),(r _ _).2.2.mpr ?_⟩
     by_cases hi:i=k
     · subst hi;exact (h1_zsame _ aq.2).1
     · exact ((h1_zother _ (hrepsn_disj k i (Ne.symm hi))).2.2 _).mpr aq.2
private lemma _bP {d m f_cur : ℕ}
   {x y z:Perm (Fin d)} (au:x * y * z=1) (b1:Transitive x y z)
   (lens:Fin m→ ℕ) (reps:Fin m→ Fin d)
   (b2:fullCycleType z=Finset.univ.val.map lens)
   (w : ∀ i:Fin m,oL z (reps i)=lens i)
   (u : ∀ i j:Fin m,i≠ j→ ¬ z.SameCycle (reps i) (reps j))
   (f_anchor:Fin d) (aj:oL x f_anchor=f_cur)
   (f_ok:Fin m→ Prop) (f_reps:Fin m→ Fin d)
   (a8 : ∀ i:Fin m,f_ok i→ x.SameCycle f_anchor (f_reps i)∧z.SameCycle (reps i) (f_reps i))
   (u1_p:Fin m→ ℕ) (af : ∀ i:Fin m,0 < u1_p i→ f_ok i) (n : ℕ) (hn:n≤ m) :
   let tot := ∑ j:Fin m,if j.val < n then u1_p j else 0;let lens':Fin m→ ℕ := fun i => lens i+if i.val < n then u1_p i else 0
   ∃ (x' y' z':Perm (Fin (d+tot)))
     (reps':Fin m→ Fin (d+tot))
     (f_anchor':Fin (d+tot))
     (f_reps':Fin m→ Fin (d+tot)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'+{f_cur}=fullCycleType x+{f_cur+tot} ∧
     fullCycleType y'=fullCycleType y+Multiset.replicate tot 1 ∧
     fullCycleType z'=Finset.univ.val.map lens' ∧
     (∀ i:Fin m,oL z' (reps' i)=lens' i) ∧
     (∀ i j:Fin m,i≠ j→ ¬ z'.SameCycle (reps' i) (reps' j)) ∧
     oL x' f_anchor'=f_cur+tot ∧
     (∀ i:Fin m,f_ok i→ x'.SameCycle f_anchor' (f_reps' i)∧z'.SameCycle (reps' i) (f_reps' i)):=by
 induction n with
 | zero =>
   dsimp only
   have av:(∑ j:Fin m,if j.val < 0 then u1_p j else 0)=0:=by simp
   have ab:(fun i:Fin m => lens i+if i.val < 0 then u1_p i else 0)=lens:=by
     funext i;simp
   rw [av,ab]
   exact ⟨x,y,z,reps,f_anchor,f_reps,au,b1,by simp,by simp,b2,
     fun i => by rw [w i];exact (congrFun ab i).symm,
     u,by simpa using aj,a8⟩
 | succ n ih =>
   dsimp only at ih ⊢;let f := ∑ j:Fin m,if j.val < n then u1_p j else 0;let k:Fin m→ ℕ := fun i => lens i+if i.val < n then u1_p i else 0
   rcases ih (by omega) with
     ⟨xn,yn,zn,l,as,r,ac,al,am,an,ao,
       hrepsn_oL,hrepsn_disj,hfan_oL,hfrepsn⟩
   let o:Fin m:=⟨n,by omega⟩
   let mm:=u1_p o
   have b:(∑ j:Fin m,if j.val < n+1 then u1_p j else 0)=f+mm:=by
     dsimp only [f,mm,o]
     have ag : ∀ j:Fin m,
         (if j.val < n+1 then u1_p j else 0) =
           (if j.val < n then u1_p j else 0)+(if j=⟨n,by omega⟩ then u1_p j else 0):=by
       intro j
       by_cases ar:j.val < n
       · have aw:j.val < n+1:=by omega
         have b0:j≠ ⟨n,by omega⟩:=fun h => by rw [h] at ar;exact lt_irrefl _ ar
         simp [ar,aw,b0]
       · by_cases heq:j=⟨n,by omega⟩
         · rw [heq];simp
         · have ax : ¬ j.val < n+1:=fun h => heq (Fin.ext (by dsimp;omega))
           simp [ar,ax,heq]
     simp_rw [ag,sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true]
   let lens':Fin m→ ℕ := fun i => lens i+if i.val < n+1 then u1_p i else 0
   have g:lens'=Function.update k o (k o+mm):=by
     funext i
     by_cases hi:i=o
     · subst hi;rw [Function.update_self];dsimp only [lens',k,o,mm]
       have h1:n < n+1:=by omega
       have h2 : ¬ n < n:=by omega
       rw [if_pos h1,if_neg h2,add_zero]
     · rw [Function.update_of_ne hi];dsimp only [lens',k];have b0:i.val≠ n:=fun h => hi (Fin.ext h)
       have heq:(i.val < n+1)↔(i.val < n):=by omega
       by_cases h1:i.val < n
       · rw [if_pos h1,if_pos (heq.mpr h1)]
       · rw [if_neg h1,if_neg (mt heq.mp h1)]
   by_cases a3:mm=0
   · have a0:d+f=d+(∑ j:Fin m,if j.val < n+1 then u1_p j else 0):=by
       rw [b,a3];omega
     have s:lens'=k:=by rw [g,a3,add_zero,Function.update_eq_self]
     rcases _z a0 ac al with
       ⟨v,a4,a5,a6,a7,_,p,t⟩
     set e:=finCongr a0
     refine ⟨e.permCongr xn,e.permCongr yn,e.permCongr zn,
       fun i => e (l i),e as,fun i => e (r i),
       v,a4,
       by rw [a5];rw [b,a3,add_zero] at *;exact am,
       by rw [a6];rw [b,a3,add_zero] at *;exact an,
       by change fullCycleType _=Finset.univ.val.map lens';rw [a7,s];exact ao,
       fun i => by change oL _ _=lens' i;rw [(t _).2.2,s];exact hrepsn_oL i,
       fun i j hij hsc => hrepsn_disj i j hij ((p _ _).2.2.mp hsc),
       by rw [(t _).1];rw [b,a3,add_zero];exact hfan_oL,
       fun i hok => ⟨(p _ _).1.mpr (hfrepsn i hok).1,(p _ _).2.2.mpr (hfrepsn i hok).2⟩⟩
   · have a9:f_ok o:=af o (by omega)
     have a:=hfrepsn o a9;let q:=r o
     rcases _by ac al q mm with
       ⟨x1,y1,z1,ι1,ai,ap,ad,aq,ae,_,_,
         h1_xsame,_,_,h1_zsame,h1_zdiff⟩
     have a0:d+f+mm=d+(∑ j:Fin m,if j.val < n+1 then u1_p j else 0):=by
       rw [b];omega
     rcases _z a0 ai ap with
       ⟨v,a4,a5,a6,a7,_,p,t⟩
     set e:=finCongr a0;set x':=e.permCongr x1;set y':=e.permCongr y1;set z':=e.permCongr z1
     have a1:oL xn q=f_cur+f:=by rw [← _b a.1,hfan_oL]
     have a2:oL zn q=k o:=by rw [← _b a.2,hrepsn_oL o]
     have ak:fullCycleType x'+{f_cur}=fullCycleType x+{f_cur+(f+mm)}:=by
       rw [a5];rw [a1] at ad
       have h1:fullCycleType x1+{f_cur+f}+{f_cur} =
           fullCycleType xn+{f_cur+f+mm}+{f_cur}:=congrArg (· + {f_cur}) ad
       have h2:fullCycleType xn+{f_cur+f+mm}+{f_cur} =
           (fullCycleType xn+{f_cur})+{f_cur+(f+mm)}:=by rw [Nat.add_assoc];ac_rfl
       rw [h2,am] at h1
       have h3:(fullCycleType x1+{f_cur})+{f_cur+f} =
           (fullCycleType x+{f_cur+(f+mm)})+{f_cur+f}:=by
         calc (fullCycleType x1+{f_cur})+{f_cur+f}
             = fullCycleType x1+{f_cur+f}+{f_cur}:=by ac_rfl
           _=fullCycleType x+{f_cur+f}+{f_cur+(f+mm)}:=h1
           _=(fullCycleType x+{f_cur+(f+mm)})+{f_cur+f}:=by ac_rfl
       exact add_right_cancel h3
     have ay:fullCycleType z'=Finset.univ.val.map lens':=by
       rw [a7];rw [a2,ao] at ae;have hu:=_a5 k o (k o+mm);rw [← g] at hu;exact add_right_cancel (ae.trans hu.symm)
     refine ⟨x',y',z',fun i => e (ι1 (l i)),e (ι1 as),fun i => e (ι1 (r i)),
       v,a4,
       by rw [← b] at ak;exact ak,
       by rw [a6,aq,an,b,replicate_add];dsimp only [f];ac_rfl,
       ay,?_,?_,?_,?_⟩
     · intro i;change oL z' (e (ι1 (l i)))=lens' i;rw [(t _).2.2,g]
       by_cases hi:i=o
       · subst hi;rw [Function.update_self,(h1_zsame _ a.2.symm).2,a2]
       · rw [Function.update_of_ne hi]
         have aa : ¬ zn.SameCycle q (l i):=fun h =>
           hrepsn_disj o i (Ne.symm hi) (a.2.trans h)
         rw [(h1_zdiff _ aa).2.1,hrepsn_oL i]
     · intro i j hij hsc;have ah:=(p _ _).2.2.mp hsc
       by_cases hi:i=o
       · subst hi;have aa : ¬ zn.SameCycle q (l j):=fun h => hrepsn_disj o j hij (a.2.trans h);exact (h1_zdiff _ aa).1 ((h1_zsame _ a.2.symm).1.trans ah)
       · by_cases hj:j=o
         · subst hj;have aa : ¬ zn.SameCycle q (l i):=fun h => hrepsn_disj o i (Ne.symm hi) (a.2.trans h);exact (h1_zdiff _ aa).1 ((h1_zsame _ a.2.symm).1.trans ah.symm)
         · have aa : ¬ zn.SameCycle q (l i):=fun h => hrepsn_disj o i (Ne.symm hi) (a.2.trans h);exact hrepsn_disj i j hij (((h1_zdiff _ aa).2.2 _).mp ah)
     · rw [(t _).1,(h1_xsame as a.1.symm).2,a1,b];dsimp only [f];omega
     · intro i hok;have az:=hfrepsn i hok;have b3:=(h1_xsame as a.1.symm).1;have b4:=(h1_xsame (r i) (a.1.symm.trans az.1)).1;refine ⟨(p _ _).1.mpr (b3.symm.trans b4),(p _ _).2.2.mpr ?_⟩
       by_cases hi:i=o
       · subst hi;exact (h1_zsame _ a.2.symm).1.symm.trans (h1_zsame _ (a.2.symm.trans az.2)).1
       · have aa : ¬ zn.SameCycle q (l i):=fun h => hrepsn_disj o i (Ne.symm hi) (a.2.trans h);exact ((h1_zdiff _ aa).2.2 _).mpr az.2
private lemma _bu {d m r W_cur f_cur : ℕ}
   {x y z:Perm (Fin d)} (a2:x * y * z=1) (ac:Transitive x y z)
   (hr1:1≤ r) (hrm:r≤ m)
   (lens:Fin m→ ℕ) (reps:Fin m→ Fin d)
   (ad:fullCycleType z=Finset.univ.val.map lens)
   (f : ∀ i:Fin m,oL z (reps i)=lens i)
   (a : ∀ i j:Fin m,i≠ j→ ¬ z.SameCycle (reps i) (reps j))
   (k : ∀ i:Fin m,oL y (reps i)=W_cur∧y.SameCycle (reps ⟨0,by omega⟩) (reps i))
   (f_anchor:Fin d) (o:oL x f_anchor=f_cur)
   (f_ok:Fin m→ Prop) (f_reps:Fin m→ Fin d)
   (n : ∀ i:Fin m,f_ok i→ x.SameCycle f_anchor (f_reps i)∧z.SameCycle (reps i) (f_reps i))
   (edges:Fin (r - 1)→ Fin d)
   (p : ∀ e:Fin (r - 1),x (edges e)≠ edges e ∧
     z.SameCycle (reps ⟨e.val+1,by omega⟩) (edges e) ∧
     z.SameCycle (reps ⟨e.val,by omega⟩) (x (edges e)))
   (self_dart:Fin d) (t0 : ℕ)
   (a3:0 < t0→ x self_dart≠ self_dart ∧
     z.SameCycle (reps ⟨0,by omega⟩) self_dart∧z.SameCycle (reps ⟨0,by omega⟩) (x self_dart)) :
   let lens':Fin m→ ℕ := fun i => lens i+if i.val=0 then 2 * t0 else 0
   ∃ (x' y' z':Perm (Fin (d+2 * t0)))
     (reps':Fin m→ Fin (d+2 * t0))
     (f_anchor':Fin (d+2 * t0))
     (f_reps':Fin m→ Fin (d+2 * t0))
     (edges':Fin (r - 1)→ Fin (d+2 * t0)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=fullCycleType x+Multiset.replicate t0 2 ∧
     fullCycleType y'=fullCycleType y+Multiset.replicate t0 2 ∧
     fullCycleType z'=Finset.univ.val.map lens' ∧
     (∀ i:Fin m,oL z' (reps' i)=lens' i) ∧
     (∀ i j:Fin m,i≠ j→ ¬ z'.SameCycle (reps' i) (reps' j)) ∧
     (∀ i:Fin m,oL y' (reps' i)=W_cur∧y'.SameCycle (reps' ⟨0,by omega⟩) (reps' i)) ∧
     oL x' f_anchor'=f_cur ∧
     (∀ i:Fin m,f_ok i→ x'.SameCycle f_anchor' (f_reps' i)∧z'.SameCycle (reps' i) (f_reps' i)) ∧
     (∀ e:Fin (r - 1),x' (edges' e)≠ edges' e ∧
       z'.SameCycle (reps' ⟨e.val+1,by omega⟩) (edges' e) ∧
       z'.SameCycle (reps' ⟨e.val,by omega⟩) (x' (edges' e))):=by
 dsimp only
 by_cases ai:t0=0
 · subst ai
   have u:(fun i:Fin m => lens i+if i.val=0 then 2 * 0 else 0)=lens:=by
     funext i;simp
   rw [u]
   exact ⟨x,y,z,reps,f_anchor,f_reps,edges,a2,ac,by simp,by simp,ad,
     fun i => by rw [f i];exact (congrFun u i).symm,
     a,k,o,n,p⟩
 · have hs:=a3 (by omega)
   have s:z.SameCycle self_dart (x self_dart):=hs.2.1.symm.trans hs.2.2
   rcases _bo a2 ac self_dart hs.1 s t0 with
     ⟨x1,y1,z1,ι1,v,a1,a5,a6,a7,w,_,
       h1_yall,h1_xfmap,h1_xdiff,h1_xother,h1_zu,h1_zother⟩
   let i0:Fin m:=⟨0,by omega⟩
   let lens':Fin m→ ℕ := fun i => lens i+if i.val=0 then 2 * t0 else 0
   have g:lens'=Function.update lens i0 (lens i0+2 * t0):=by
     funext i
     by_cases hi:i=i0
     · subst hi;rw [Function.update_self];simp [lens',i0]
     · rw [Function.update_of_ne hi];have ag:i.val≠ 0:=fun h => hi (Fin.ext h);simp [lens',ag]
   have l:oL z self_dart=lens i0:=by rw [← _b hs.2.1,f i0]
   have aa:fullCycleType z1=Finset.univ.val.map lens':=by
     rw [l,ad] at w;have hu:=_a5 lens i0 (lens i0+2 * t0);rw [← g] at hu;exact add_right_cancel (w.trans hu.symm)
   have b : ∀ v1 v2:Fin d,z.SameCycle v1 v2→ z1.SameCycle (ι1 v1) (ι1 v2):=by
     intro v1 v2 hv
     by_cases h1:z.SameCycle self_dart v1
     · exact (h1_zu v1 h1).1.symm.trans (h1_zu v2 (h1.trans hv)).1
     · exact ((h1_zother v1 h1).2.2 v2).mpr hv
   let ab:Fin (d+2 * t0):=if x.SameCycle self_dart f_anchor then v f_anchor else ι1 f_anchor
   let q:Fin m→ Fin (d+2 * t0):=fun i =>
     if x.SameCycle self_dart f_anchor then v (f_reps i) else ι1 (f_reps i)
   refine ⟨x1,y1,z1,fun i => ι1 (reps i),ab,q,fun ej => ι1 (edges ej),
     a1,a5,a6,a7,aa,?_,?_,?_,?_,?_,?_⟩
   · intro i;change oL z1 (ι1 (reps i))=lens' i;rw [g]
     by_cases hi:i=i0
     · subst hi;rw [Function.update_self,(h1_zu _ hs.2.1.symm).2,l]
     · rw [Function.update_of_ne hi];have a0 : ¬ z.SameCycle self_dart (reps i):=fun h => a i0 i (Ne.symm hi) (hs.2.1.trans h);rw [(h1_zother _ a0).2.1,f i]
   · intro i j af hsc
     by_cases hi:i=i0
     · subst hi;have a0 : ¬ z.SameCycle self_dart (reps j):=fun h => a i0 j af (hs.2.1.trans h);exact (h1_zother _ a0).1 ((h1_zu _ hs.2.1.symm).1.trans hsc)
     · by_cases hj:j=i0
       · subst hj;have a0 : ¬ z.SameCycle self_dart (reps i):=fun h => a i0 i (Ne.symm hi) (hs.2.1.trans h);exact (h1_zother _ a0).1 ((h1_zu _ hs.2.1.symm).1.trans hsc.symm)
       · have a0 : ¬ z.SameCycle self_dart (reps i):=fun h => a i0 i (Ne.symm hi) (hs.2.1.trans h);exact a i j af (((h1_zother _ a0).2.2 _).mp hsc)
   · intro i
     exact ⟨by rw [(h1_yall _).1,(k i).1],((h1_yall _).2 _).mpr (k i).2⟩
   · dsimp only [ab]
     by_cases hsc:x.SameCycle self_dart f_anchor
     · simp only [hsc,ite_true];rw [(h1_xfmap f_anchor hsc).1,_b hsc,o]
     · simp only [hsc,ite_false];rw [(h1_xdiff f_anchor hsc).2.1,o]
   · intro i aj;have a8:=n i aj;dsimp only [ab,q]
     by_cases hsc:x.SameCycle self_dart f_anchor
     · simp only [hsc,ite_true];have ah:=h1_xfmap f_anchor hsc;have ae:=h1_xfmap (f_reps i) (hsc.trans a8.1);exact ⟨ah.2.1.symm.trans ae.2.1,(b _ _ a8.2).trans ae.2.2⟩
     · simp only [hsc,ite_false];exact ⟨((h1_xdiff f_anchor hsc).2.2 _).mpr a8.1,b _ _ a8.2⟩
   · intro ej;have a9:=p ej
     have a4:edges ej≠ self_dart:=fun h => by
       have hsc:z.SameCycle (reps i0) (reps ⟨ej.val+1,by omega⟩) :=
         hs.2.1.trans (h ▸ a9.2.1.symm)
       have t:i0≠ ⟨ej.val+1,by omega⟩:=fun hidx => by
         have:=congrArg Fin.val hidx;dsimp [i0] at this;omega
       exact a _ _ t hsc
     have ho:=h1_xother (edges ej) a4;exact ⟨ho.2 a9.1,b _ _ a9.2.1,(b _ _ a9.2.2).trans ho.1⟩
private lemma _U {n : ℕ} (f:Fin n→ ℕ) :
   Finset.univ.val.map f=((ofFn f:List ℕ):Multiset ℕ):=by
 rw [List.ofFn_eq_map,← Multiset.map_coe];rfl
private lemma _w {n : ℕ} (f:Fin n→ ℕ) :
   (ofFn f).sum = ∑ i:Fin n,f i:=by
 rw [← Multiset.sum_coe,← _U];rfl
private lemma _bA {L0 m r m2_ones m1_ones m1_path m2_path : ℕ}
   (hr2:2≤ r) (hrm:r≤ m)
   (x:m2_ones+m1_ones=m - r)
   (y:m1_path+m2_path=r - 1)
   (z:1≤ m1_path)
   (c0:Fin m→ ℕ)
   (g : ∀ i:Fin m,1≤ c0 i)
   (k : ∀ i:Fin m,r≤ i.val→ c0 i=1)
   (n : ∀ i:Fin m,0 < m2_path→ m1_path≤ i.val→ i.val < r→ 2≤ c0 i)
   (p:(∑ i:Fin r,c0 ⟨i.val,by omega⟩)=L0+m1_path+2 * m2_path) :
   let cs_f:List ℕ := ofFn (fun j:Fin (m1_path - 1) => c0 ⟨j.val+1,by omega⟩)
   let cs_x2:List ℕ := ofFn (fun j:Fin m2_path => c0 ⟨m1_path+j.val,by omega⟩)
   ofFn c0=[c0 ⟨0,by omega⟩] ++ cs_f ++ cs_x2 ++ [c0 ⟨r - 1,by omega⟩] ++
     List.replicate (m2_ones+m1_ones) 1 ∧
   c0 ⟨0,by omega⟩+cs_f.sum+cs_x2.sum+c0 ⟨r - 1,by omega⟩=L0+m1_path+2 * m2_path ∧
   (∀ v ∈ cs_f,1≤ v) ∧
   (∀ v ∈ cs_x2,2≤ v) ∧
   c0 ⟨0,by omega⟩≤ L0 ∧
   1≤ cs_x2.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path ∧
   (cs_x2≠ []→ 2≤ c0 ⟨r - 1,by omega⟩):=by
 intro cs_f cs_x2
 have h:ofFn (fun i:Fin r => c0 ⟨i.val,by omega⟩) =
     [c0 ⟨0,by omega⟩] ++ cs_f ++ cs_x2 ++ [c0 ⟨r - 1,by omega⟩]:=by
   apply ext_getElem (by simp [cs_f,cs_x2];omega)
   intro i a5 a6;rw [getElem_ofFn]
   by_cases h0:i=0
   · subst h0;simp
   · by_cases h1:i < m1_path
     · have o:i < ([c0 ⟨0,by omega⟩] ++ cs_f).length:=by simp [cs_f];omega
       rw [List.getElem_append_left (by simp [cs_f,cs_x2];omega),
         List.getElem_append_left o,
         List.getElem_append_right (by simp;omega)]
       simp only [List.length_singleton,cs_f,getElem_ofFn]
       congr 1;exact Fin.ext (by dsimp;omega)
     · by_cases h2:i < r - 1
       · have o:i < ([c0 ⟨0,by omega⟩] ++ cs_f ++ cs_x2).length:=by simp [cs_f,cs_x2];omega
         rw [List.getElem_append_left o,
           List.getElem_append_right (by simp [cs_f];omega)]
         simp only [List.length_append,List.length_singleton,List.length_ofFn,cs_f,cs_x2,
           getElem_ofFn]
         congr 1;exact Fin.ext (by dsimp;omega)
       · have a0:i=r - 1:=by simp at a5;omega
         rw [List.getElem_append_right (by simp [cs_f,cs_x2];omega)]
         simp only [List.length_append,List.length_singleton,List.length_ofFn,cs_f,cs_x2]
         have hz:i - (1+(m1_path - 1)+m2_path)=0:=by omega
         simp only [hz,List.getElem_singleton]
         congr 1;exact Fin.ext (by dsimp;omega)
 have q:ofFn c0 =
     [c0 ⟨0,by omega⟩] ++ cs_f ++ cs_x2 ++ [c0 ⟨r - 1,by omega⟩] ++
       List.replicate (m2_ones+m1_ones) 1:=by
   apply ext_getElem (by simp [cs_f,cs_x2];omega)
   intro i a5 a6
   by_cases hir:i < r
   · rw [List.getElem_append_left (by simp [cs_f,cs_x2];omega)]
     have w:=congrArg (fun l => l[i]?) h
     have a1:=getElem_ofFn (f:=fun j:Fin r => c0 ⟨j.val,by omega⟩) (i:=i) (by simp;omega)
     have a2:(ofFn (fun j:Fin r => c0 ⟨j.val,by omega⟩))[i]? = some (c0 ⟨i,by omega⟩):=by
       rw [List.getElem?_eq_getElem (by simp;omega),a1]
     have a3:([c0 ⟨0,by omega⟩] ++ cs_f ++ cs_x2 ++ [c0 ⟨r - 1,by omega⟩])[i]? =
         some (([c0 ⟨0,by omega⟩] ++ cs_f ++ cs_x2 ++ [c0 ⟨r - 1,by omega⟩])[i]'(by simp [cs_f,cs_x2];omega)) :=
       List.getElem?_eq_getElem (by simp [cs_f,cs_x2];omega)
     rw [a2,a3] at w;rw [getElem_ofFn];exact Option.some.inj w
   · rw [List.getElem_append_right (by simp [cs_f,cs_x2];omega),getElem_replicate,
       getElem_ofFn]
     exact k ⟨i,by simp at a5;omega⟩ (by dsimp only;omega)
 have e:c0 ⟨0,by omega⟩+cs_f.sum+cs_x2.sum+c0 ⟨r - 1,by omega⟩ =
     L0+m1_path+2 * m2_path:=by
   have h1:=congrArg List.sum h;rw [_w,p] at h1;simp only [List.sum_append,List.sum_singleton] at h1;omega
 have b : ∀ v ∈ cs_f,1≤ v:=by
   intro v hv;rw [List.mem_ofFn] at hv;rcases hv with ⟨j,rfl⟩;exact g _
 have a : ∀ v ∈ cs_x2,2≤ v:=by
   intro v hv;rw [List.mem_ofFn] at hv;rcases hv with ⟨j,rfl⟩;have hj:=j.isLt
   exact n _ (by omega) (by dsimp;omega) (by dsimp;omega)
 have t:m1_path - 1≤ cs_f.sum:=by
   have h1:=_ai b
   rw [show cs_f.length=m1_path - 1 by simp [cs_f]] at h1;omega
 have s:2 * m2_path≤ cs_x2.sum:=by
   have h1:=_ai a
   rw [show cs_x2.length=m2_path by simp [cs_x2]] at h1;omega
 have u:1≤ c0 ⟨r - 1,by omega⟩:=g _
 have d:0 < m2_path→ 2≤ c0 ⟨r - 1,by omega⟩:=fun hm2p =>
   n _ hm2p (by dsimp;omega) (by dsimp;omega)
 refine ⟨q,e,b,a,by omega,by omega,fun hne => ?_⟩
 have hm2p:0 < m2_path:=by
   by_contra h0
   have a4:m2_path=0:=by omega
   apply hne;apply List.eq_nil_of_length_eq_zero;simp [cs_x2,a4]
 exact d hm2p
private lemma _bH {d2 L0 f2 k2 s m m2_ones m1_ones dist0 self_step : ℕ}
   {x2 y2 z2:Perm (Fin d2)} (u:x2 * y2 * z2=1) (a2:Transitive x2 y2 z2)
   (a3:fullCycleType x2=f2::ₘ(Multiset.replicate k2 2+Multiset.replicate s 1))
   (a4:fullCycleType y2={d2})
   (a5:fullCycleType z2=L0::ₘMultiset.replicate (m2_ones+m1_ones) 1)
   (p2 s2:Fin d2) (ones2_2:Fin m2_ones→ Fin d2) (ones1_2:Fin m1_ones→ Fin d2)
   (v:oL z2 s2=L0) (w:oL x2 p2=f2)
   (n:x2 s2≠ s2)
   (p:x2 s2=(z2 ^ self_step) s2) (q:x2 p2=(z2 ^ dist0) s2)
   (b : ∀ j:Fin m2_ones,oL z2 (ones2_2 j)=1 ∧ ¬ z2.SameCycle s2 (ones2_2 j))
   (a : ∀ j:Fin m1_ones,oL z2 (ones1_2 j)=1 ∧ ¬ z2.SameCycle s2 (ones1_2 j) ∧
     x2.SameCycle p2 (ones1_2 j))
   (d : ∀ j1 j2:Fin m2_ones,j1≠ j2→ ¬ z2.SameCycle (ones2_2 j1) (ones2_2 j2))
   (f : ∀ j1 j2:Fin m1_ones,j1≠ j2→ ¬ z2.SameCycle (ones1_2 j1) (ones1_2 j2))
   (k : ∀ j1:Fin m2_ones,∀ j2:Fin m1_ones,¬ z2.SameCycle (ones2_2 j1) (ones1_2 j2))
   (hm1:1≤ m) (a1:m2_ones+m1_ones=m - 1)
   (c0:Fin m→ ℕ)
   (o:c0 ⟨0,by omega⟩=L0)
   (g : ∀ i:Fin m,1≤ i.val→ c0 i=1) :
   ∃ (x y z:Perm (Fin d2)) (reps:Fin m→ Fin d2)
     (self_dart f_anchor:Fin d2) (f_reps:Fin m→ Fin d2)
     (edges:Fin 0→ Fin d2),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=f2::ₘ(Multiset.replicate k2 2+Multiset.replicate s 1) ∧
     fullCycleType y={d2} ∧
     fullCycleType z=Finset.univ.val.map c0 ∧
     (∀ i:Fin m,oL z (reps i)=c0 i) ∧
     (∀ i j:Fin m,i≠ j→ ¬ z.SameCycle (reps i) (reps j)) ∧
     oL x f_anchor=f2 ∧
     (∀ i:Fin m,(i.val≤ 0∨1+m2_ones≤ i.val) →
       x.SameCycle f_anchor (f_reps i)∧z.SameCycle (reps i) (f_reps i)) ∧
     (∀ e:Fin 0,x (edges e)≠ edges e ∧
       z.SameCycle (reps ⟨e.val+1,by omega⟩) (edges e) ∧
       z.SameCycle (reps ⟨e.val,by omega⟩) (x (edges e))) ∧
     (dist0+1≤ c0 ⟨0,by omega⟩→ x self_dart≠ self_dart ∧
       z.SameCycle (reps ⟨0,by omega⟩) self_dart ∧
       z.SameCycle (reps ⟨0,by omega⟩) (x self_dart)):=by
 have l:ofFn c0=L0 :: List.replicate (m2_ones+m1_ones) 1:=by
   apply ext_getElem (by simp;omega)
   intro i aa hi2;rw [getElem_ofFn]
   cases i with
   | zero => exact o
   | succ i' =>
     simp only [getElem_cons_succ,getElem_replicate]
     exact g ⟨i'+1,by simp at aa;omega⟩ (by dsimp only;omega)
 have a6:fullCycleType z2=Finset.univ.val.map c0:=by
   rw [_U,l,a5];rfl
 let reps:Fin m→ Fin d2:=fun i =>
   if h0:i.val=0 then s2
   else if h2:i.val < 1+m2_ones then ones2_2 ⟨i.val - 1,by omega⟩
   else ones1_2 ⟨i.val - (1+m2_ones),by omega⟩
 let f_reps:Fin m→ Fin d2:=fun i =>
   if h0:i.val=0 then x2 p2
   else if h2:i.val < 1+m2_ones then s2
   else ones1_2 ⟨i.val - (1+m2_ones),by omega⟩
 refine ⟨x2,y2,z2,reps,s2,p2,f_reps,Fin.elim0,
   u,a2,a3,a4,a6,?_,?_,w,?_,fun e => e.elim0,?_⟩
 · intro i;dsimp only [reps]
   by_cases h0:i.val=0
   · rw [dif_pos h0,v]
     have a0:i=⟨0,by omega⟩:=Fin.ext h0
     rw [a0,o]
   · rw [dif_neg h0,g i (by omega)]
     by_cases h2:i.val < 1+m2_ones
     · rw [dif_pos h2,(b _).1]
     · rw [dif_neg h2,(a _).1]
 · intro i j a8;dsimp only [reps]
   by_cases a0:i.val=0 <;> by_cases a7:j.val=0
   · exfalso;exact a8 (Fin.ext (by omega))
   · rw [dif_pos a0,dif_neg a7]
     by_cases t:j.val < 1+m2_ones
     · rw [dif_pos t];exact (b _).2
     · rw [dif_neg t];exact (a _).2.1
   · rw [dif_neg a0,dif_pos a7]
     by_cases hi2:i.val < 1+m2_ones
     · rw [dif_pos hi2];intro h;exact (b _).2 h.symm
     · rw [dif_neg hi2];intro h;exact (a _).2.1 h.symm
   · rw [dif_neg a0,dif_neg a7]
     by_cases hi2:i.val < 1+m2_ones <;> by_cases t:j.val < 1+m2_ones
     · rw [dif_pos hi2,dif_pos t]
       have r:(⟨i.val - 1,by omega⟩:Fin m2_ones)≠ ⟨j.val - 1,by omega⟩:=fun h =>
         a8 (Fin.ext (by have:=congrArg (Fin.val:Fin m2_ones→ ℕ) h;dsimp at this;omega))
       exact d _ _ r
     · rw [dif_pos hi2,dif_neg t];exact k _ _
     · rw [dif_neg hi2,dif_pos t];intro h;exact k _ _ h.symm
     · rw [dif_neg hi2,dif_neg t]
       have r:(⟨i.val - (1+m2_ones),by omega⟩:Fin m1_ones) ≠
           ⟨j.val - (1+m2_ones),by omega⟩:=fun h =>
         a8 (Fin.ext (by have:=congrArg (Fin.val:Fin m1_ones→ ℕ) h;dsimp at this;omega))
       exact f _ _ r
 · intro i hok;dsimp only [reps,f_reps]
   by_cases h0:i.val=0
   · rw [dif_pos h0,dif_pos h0]
     exact ⟨⟨1,by simp⟩,by rw [q];exact _q rfl⟩
   · have a9 : ¬ i.val < 1+m2_ones:=by omega
     rw [dif_neg h0,dif_neg a9,dif_neg h0,dif_neg a9];exact ⟨(a _).2.2,SameCycle.refl _ _⟩
 · intro _;dsimp only [reps]
   have h0:((⟨0,by omega⟩:Fin m).val)=0:=rfl
   rw [dif_pos h0]
   exact ⟨n,SameCycle.refl _ _,by rw [p];exact _q rfl⟩
private lemma _c6 {d2 d4 d5 m r m2_ones m1_ones m1_path m2_path nf nx2 : ℕ}
   (ag:2≤ r) (hrm:r≤ m)
   (o:m2_ones+m1_ones=m - r)
   (a3:m1_path+m2_path=r - 1)
   (ah:1≤ m1_path)
   (ai:nf=m1_path - 1) (af:nx2=m2_path)
   {z2:Perm (Fin d2)} {z3:Perm (Fin (d2+1))} {z4:Perm (Fin d4)} {z5:Perm (Fin d5)}
   (ι4:Fin (d2+1) ↪ Fin d4) (ι5:Fin d4 ↪ Fin d5)
   (q2:Fin d2) (ones2_2:Fin m2_ones→ Fin d2) (ones1_2:Fin m1_ones→ Fin d2)
   (reps4:Fin nf→ Fin d4) (tend4:Fin d4)
   (reps5:Fin nx2→ Fin d5) (tend5:Fin d5)
   (p : ∀ j1 j2:Fin m2_ones,j1≠ j2→ ¬ z2.SameCycle (ones2_2 j1) (ones2_2 j2))
   (q : ∀ j1 j2:Fin m1_ones,j1≠ j2→ ¬ z2.SameCycle (ones1_2 j1) (ones1_2 j2))
   (a6 : ∀ j1:Fin m2_ones,∀ j2:Fin m1_ones,¬ z2.SameCycle (ones2_2 j1) (ones1_2 j2))
   (g : ∀ j:Fin m2_ones,¬ z3.SameCycle 0 (ones2_2 j).succ ∧
     ¬ z3.SameCycle q2.succ (ones2_2 j).succ ∧
     (∀ w:Fin d2,z3.SameCycle (ones2_2 j).succ w.succ↔z2.SameCycle (ones2_2 j) w))
   (k : ∀ j:Fin m1_ones,¬ z3.SameCycle 0 (ones1_2 j).succ ∧
     ¬ z3.SameCycle q2.succ (ones1_2 j).succ ∧
     (∀ w:Fin d2,z3.SameCycle (ones1_2 j).succ w.succ↔z2.SameCycle (ones1_2 j) w))
   (y : ∀ j:Fin nf,¬ z4.SameCycle tend4 (reps4 j))
   (a7 : ∀ j1 j2:Fin nf,j1≠ j2→ ¬ z4.SameCycle (reps4 j1) (reps4 j2))
   (d : ∀ v:Fin (d2+1),¬ z3.SameCycle 0 v →
     ¬ z4.SameCycle tend4 (ι4 v)∧(∀ j:Fin nf,¬ z4.SameCycle (reps4 j) (ι4 v)) ∧
     (∀ w:Fin (d2+1),z4.SameCycle (ι4 v) (ι4 w)↔z3.SameCycle v w))
   (a4 : ¬ z4.SameCycle tend4 (ι4 q2.succ)∧(∀ j:Fin nf,¬ z4.SameCycle (reps4 j) (ι4 q2.succ)) ∧
     (∀ w:Fin (d2+1),z4.SameCycle (ι4 q2.succ) (ι4 w)↔z3.SameCycle q2.succ w))
   (z : ∀ j:Fin nx2,¬ z5.SameCycle tend5 (reps5 j))
   (a8 : ∀ j1 j2:Fin nx2,j1≠ j2→ ¬ z5.SameCycle (reps5 j1) (reps5 j2))
   (e : ∀ v:Fin d4,¬ z4.SameCycle tend4 v →
     ¬ z5.SameCycle tend5 (ι5 v)∧(∀ j:Fin nx2,¬ z5.SameCycle (reps5 j) (ι5 v)) ∧
     (∀ w:Fin d4,z5.SameCycle (ι5 v) (ι5 w)↔z4.SameCycle v w)) :
   let reps:Fin m→ Fin d5:=fun i =>
     if h0:i.val=0 then ι5 (ι4 q2.succ)
     else if hf_i:i.val < m1_path then ι5 (reps4 ⟨i.val - 1,by omega⟩)
     else if hx2_i:i.val < r - 1 then reps5 ⟨i.val - m1_path,by omega⟩
     else if hlast:i.val=r - 1 then tend5
     else if h2:i.val < r+m2_ones then ι5 (ι4 (ones2_2 ⟨i.val - r,by omega⟩).succ)
     else ι5 (ι4 (ones1_2 ⟨i.val - (r+m2_ones),by omega⟩).succ)
   ∀ i j:Fin m,i≠ j→ ¬ z5.SameCycle (reps i) (reps j):=by
 intro reps;have u:=e (ι4 q2.succ) a4.1
 have x : ∀ a b:Fin m,a.val < b.val→ ¬ z5.SameCycle (reps a) (reps b):=by
   intro a b a2 f;dsimp only [reps] at f
   by_cases aa:a.val=0
   · rw [dif_pos aa,dif_neg (show ¬ b.val=0 by clear * - a2 aa;omega)] at f
     by_cases ae:b.val < m1_path
     · rw [dif_pos ae] at f;exact a4.2.1 _ ((u.2.2 _).mp f).symm
     · rw [dif_neg ae] at f
       by_cases s:b.val < r - 1
       · rw [dif_pos s] at f;exact u.2.1 _ f.symm
       · rw [dif_neg s] at f
         by_cases l:b.val=r - 1
         · rw [dif_pos l] at f;exact u.1 f.symm
         · rw [dif_neg l] at f
           by_cases a1:b.val < r+m2_ones
           · rw [dif_pos a1] at f;exact (g _).2.1 ((a4.2.2 _).mp ((u.2.2 _).mp f))
           · rw [dif_neg a1] at f;exact (k _).2.1 ((a4.2.2 _).mp ((u.2.2 _).mp f))
   · rw [dif_neg aa,dif_neg (show ¬ b.val=0 by clear * - a2 aa;omega)] at f
     by_cases ab:a.val < m1_path
     · rw [dif_pos ab] at f
       have a5:=e _ (y ⟨a.val - 1,by clear * - aa ab ai;omega⟩)
       by_cases ae:b.val < m1_path
       · rw [dif_pos ae] at f
         have a0:(⟨a.val - 1,by clear * - aa ab ai;omega⟩:Fin nf) ≠
             ⟨b.val - 1,by clear * - a2 aa ae ai;omega⟩:=fun h => by
           have:=congrArg (Fin.val:Fin nf→ ℕ) h;dsimp at this;clear * - a2 aa this;omega
         exact a7 _ _ a0 ((a5.2.2 _).mp f)
       · rw [dif_neg ae] at f
         by_cases s:b.val < r - 1
         · rw [dif_pos s] at f;exact a5.2.1 _ f.symm
         · rw [dif_neg s] at f
           by_cases l:b.val=r - 1
           · rw [dif_pos l] at f;exact a5.1 f.symm
           · rw [dif_neg l] at f
             by_cases a1:b.val < r+m2_ones
             · rw [dif_pos a1] at f;exact (d _ (g _).1).2.1 _ ((a5.2.2 _).mp f)
             · rw [dif_neg a1] at f;exact (d _ (k _).1).2.1 _ ((a5.2.2 _).mp f)
     · rw [dif_neg ab,dif_neg (show ¬ b.val < m1_path by clear * - a2 ab;omega)] at f
       by_cases t:a.val < r - 1
       · rw [dif_pos t] at f
         by_cases s:b.val < r - 1
         · rw [dif_pos s] at f
           have a0:(⟨a.val - m1_path,by clear * - ab t a3 af;omega⟩:Fin nx2) ≠
               ⟨b.val - m1_path,by clear * - a2 ab s a3 af;omega⟩:=fun h => by
             have:=congrArg (Fin.val:Fin nx2→ ℕ) h;dsimp at this;clear * - a2 ab this;omega
           exact a8 _ _ a0 f
         · rw [dif_neg s] at f
           by_cases l:b.val=r - 1
           · rw [dif_pos l] at f;exact z _ f.symm
           · rw [dif_neg l] at f
             by_cases a1:b.val < r+m2_ones
             · rw [dif_pos a1] at f;exact (e _ (d _ (g _).1).1).2.1 _ f
             · rw [dif_neg a1] at f;exact (e _ (d _ (k _).1).1).2.1 _ f
       · rw [dif_neg t,dif_neg (show ¬ b.val < r - 1 by clear * - a2 t;omega)] at f
         by_cases n:a.val=r - 1
         · rw [dif_pos n,dif_neg (show ¬ b.val=r - 1 by clear * - a2 n;omega)] at f
           by_cases a1:b.val < r+m2_ones
           · rw [dif_pos a1] at f;exact (e _ (d _ (g _).1).1).1 f
           · rw [dif_neg a1] at f;exact (e _ (d _ (k _).1).1).1 f
         · rw [dif_neg n,dif_neg (show ¬ b.val=r - 1 by clear * - a2 n t;omega)] at f
           by_cases a9:a.val < r+m2_ones
           · rw [dif_pos a9] at f
             have ac:=g ⟨a.val - r,by clear * - t n a9 ag;omega⟩
             have ad:=d _ ac.1;have a5:=e _ ad.1
             by_cases a1:b.val < r+m2_ones
             · rw [dif_pos a1] at f
               have a0:(⟨a.val - r,by clear * - t n a9 ag;omega⟩:Fin m2_ones) ≠
                   ⟨b.val - r,by clear * - a2 t n a1 ag;omega⟩:=fun h => by
                 have:=congrArg (Fin.val:Fin m2_ones→ ℕ) h;dsimp at this;clear * - a2 t n ag this;omega
               exact p _ _ a0 ((ac.2.2 _).mp ((ad.2.2 _).mp ((a5.2.2 _).mp f)))
             · rw [dif_neg a1] at f;exact a6 _ _ ((ac.2.2 _).mp ((ad.2.2 _).mp ((a5.2.2 _).mp f)))
           · rw [dif_neg a9,dif_neg (show ¬ b.val < r+m2_ones by clear * - a2 a9;omega)] at f
             have ac:=k ⟨a.val - (r+m2_ones),by clear * - a9 o a;omega⟩
             have ad:=d _ ac.1;have a5:=e _ ad.1
             have a0:(⟨a.val - (r+m2_ones),by clear * - a9 o a;omega⟩:Fin m1_ones) ≠
                 ⟨b.val - (r+m2_ones),by clear * - a2 a9 o b;omega⟩:=fun h => by
               have:=congrArg (Fin.val:Fin m1_ones→ ℕ) h;dsimp at this;clear * - a2 a9 this;omega
             exact q _ _ a0 ((ac.2.2 _).mp ((ad.2.2 _).mp ((a5.2.2 _).mp f)))
 intro i j aj f;rcases lt_or_gt_of_ne (fun h => aj (Fin.ext h)) with ak | al
 · exact x i j ak f
 · exact x j i al f.symm
private lemma _c0 {d2 d4 d5 m r m2_ones m1_ones m1_path m2_path nf nx2 : ℕ}
   (hr2:2≤ r) (hrm:r≤ m)
   (a9:m2_ones+m1_ones=m - r)
   (b:m1_path+m2_path=r - 1)
   (e:1≤ m1_path)
   (s:nf=m1_path - 1) (p:nx2=m2_path)
   {x4 z4:Perm (Fin d4)} {x5 z5:Perm (Fin d5)}
   (ι4:Fin (d2+1) ↪ Fin d4) (ι5:Fin d4 ↪ Fin d5)
   (q2:Fin d2) (ones2_2:Fin m2_ones→ Fin d2) (ones1_2:Fin m1_ones→ Fin d2)
   (reps4 edges4:Fin nf→ Fin d4) (tend4:Fin d4)
   (reps5 edges5:Fin nx2→ Fin d5) (tend5:Fin d5)
   (a5:x4 (ι4 0) = ι4 q2.succ)
   (f : ∀ j:Fin nf,¬ z4.SameCycle tend4 (reps4 j))
   (t : ∀ j:Fin nf,x4 (edges4 j)≠ edges4 j ∧
     z4.SameCycle (reps4 j) (x4 (edges4 j)) ∧
     (if hlt:j.val+1 < nf then z4.SameCycle (reps4 ⟨j.val+1,hlt⟩) (edges4 j)
      else z4.SameCycle tend4 (edges4 j)))
   (a0 : ∀ hne:0 < nf,reps4 ⟨0,hne⟩ = ι4 0)
   (u : ∀ hne:0 < nf,edges4 ⟨nf - 1,by omega⟩=tend4)
   (a4:nf=0→ tend4 = ι4 0)
   (x : ∀ j:Fin nx2,x5 (edges5 j)≠ edges5 j ∧
     z5.SameCycle (reps5 j) (x5 (edges5 j)) ∧
     (if hlt:j.val+1 < nx2 then z5.SameCycle (reps5 ⟨j.val+1,hlt⟩) (edges5 j)
      else z5.SameCycle tend5 (edges5 j)))
   (l : ∀ v:Fin d4,x5 (ι5 v) = ι5 (x4 v))
   (k : ∀ v:Fin d4,¬ z4.SameCycle tend4 v →
     ∀ w:Fin d4,z5.SameCycle (ι5 v) (ι5 w)↔z4.SameCycle v w)
   (a:z5.SameCycle
     (if h:m1_path < r - 1 then reps5 ⟨0,by omega⟩ else tend5) (ι5 tend4)) :
   let reps:Fin m→ Fin d5:=fun i =>
     if h0:i.val=0 then ι5 (ι4 q2.succ)
     else if hf_i:i.val < m1_path then ι5 (reps4 ⟨i.val - 1,by omega⟩)
     else if hx2_i:i.val < r - 1 then reps5 ⟨i.val - m1_path,by omega⟩
     else if hlast:i.val=r - 1 then tend5
     else if h2:i.val < r+m2_ones then ι5 (ι4 (ones2_2 ⟨i.val - r,by omega⟩).succ)
     else ι5 (ι4 (ones1_2 ⟨i.val - (r+m2_ones),by omega⟩).succ)
   let edges:Fin (r - 1)→ Fin d5:=fun ej =>
     if h0:ej.val=0 then ι5 (ι4 0)
     else if hf_e:ej.val < m1_path then ι5 (edges4 ⟨ej.val - 1,by omega⟩)
     else edges5 ⟨ej.val - m1_path,by omega⟩
   ∀ ej:Fin (r - 1),x5 (edges ej)≠ edges ej ∧
     z5.SameCycle (reps ⟨ej.val+1,by omega⟩) (edges ej) ∧
     z5.SameCycle (reps ⟨ej.val,by omega⟩) (x5 (edges ej)):=by
 intro reps edges ej;dsimp only [edges,reps]
 by_cases h0:ej.val=0
 · rw [dif_pos h0]
   have a3:x5 (ι5 (ι4 0)) = ι5 (ι4 q2.succ):=by rw [l,a5]
   have a6:x5 (ι5 (ι4 0))≠ ι5 (ι4 0):=by
     rw [a3];intro ad;exact Fin.succ_ne_zero q2 (ι4.injective (ι5.injective ad))
   refine ⟨a6,?_,by rw [dif_pos h0,a3]⟩
   rw [dif_neg (show ¬ (ej.val+1)=0 by omega)]
   by_cases o:ej.val+1 < m1_path
   · rw [dif_pos o]
     have g:0 < nf:=by clear * - h0 o s;omega
     have y:(⟨ej.val+1 - 1,by clear * - h0 o s;omega⟩:Fin nf)=⟨0,g⟩ :=
       Fin.ext (by dsimp;clear * - h0;omega)
     rw [y,a0 g]
   · rw [dif_neg o]
     have ac:tend4 = ι4 0:=a4 (by clear * - h0 o e s;omega)
     rw [← ac]
     by_cases d:ej.val+1 < r - 1
     · rw [dif_pos d]
       have hlt:m1_path < r - 1:=by clear * - h0 o d e;omega
       have z:=a;rw [dif_pos hlt] at z
       have y:(⟨ej.val+1 - m1_path,by clear * - h0 o d b p;omega⟩:Fin nx2) =
           ⟨0,by clear * - hlt b p;omega⟩ :=
         Fin.ext (by dsimp;clear * - h0 o e;omega)
       rw [y];exact z
     · rw [dif_neg d,dif_pos (show ej.val+1=r - 1 by clear * - ej d;omega)]
       have hlt : ¬ m1_path < r - 1:=by clear * - h0 o d e;omega
       have z:=a;rw [dif_neg hlt] at z;exact z
 · rw [dif_neg h0]
   by_cases hf_e:ej.val < m1_path
   · rw [dif_pos hf_e]
     have ab:=t ⟨ej.val - 1,by clear * - h0 hf_e s;omega⟩
     have a7:x5 (ι5 (edges4 ⟨ej.val - 1,by clear * - h0 hf_e s;omega⟩)) ≠
         ι5 (edges4 ⟨ej.val - 1,by clear * - h0 hf_e s;omega⟩):=by
       rw [l];exact fun h => ab.1 (ι5.injective h)
     refine ⟨a7,?_,?_⟩
     · rw [dif_neg (show ¬ ej.val+1=0 by omega)]
       by_cases a2:ej.val+1 < m1_path
       · rw [dif_pos a2]
         have a8:ej.val - 1+1 < nf:=by clear * - h0 a2 s;omega
         have h2:=ab.2.2;rw [dif_pos a8] at h2
         have n:(⟨ej.val+1 - 1,by clear * - a2 s;omega⟩:Fin nf) =
             ⟨ej.val - 1+1,a8⟩:=Fin.ext (by dsimp;clear * - h0;omega)
         rw [n];exact (k _ (f _) _).mpr h2
       · rw [dif_neg a2]
         have g:0 < nf:=by clear * - h0 hf_e s;omega
         have q:(⟨ej.val - 1,by clear * - h0 hf_e s;omega⟩:Fin nf) =
             ⟨nf - 1,by clear * - g;omega⟩ :=
           Fin.ext (by dsimp;clear * - h0 hf_e a2 s;omega)
         rw [q,u g]
         by_cases d:ej.val+1 < r - 1
         · rw [dif_pos d]
           have hlt:m1_path < r - 1:=by clear * - hf_e a2 d;omega
           have z:=a;rw [dif_pos hlt] at z
           have y:(⟨ej.val+1 - m1_path,by clear * - hf_e a2 d b p;omega⟩:Fin nx2) =
               ⟨0,by clear * - hlt b p;omega⟩ :=
             Fin.ext (by dsimp;clear * - hf_e a2;omega)
           rw [y];exact z
         · rw [dif_neg d,dif_pos (show ej.val+1=r - 1 by clear * - ej d;omega)]
           have hlt : ¬ m1_path < r - 1:=by clear * - hf_e a2 d;omega
           have z:=a;rw [dif_neg hlt] at z;exact z
     · rw [dif_neg h0,dif_pos hf_e,l];exact (k _ (f _) _).mpr ab.2.1
   · rw [dif_neg hf_e]
     have aa:=x ⟨ej.val - m1_path,by clear * - ej hf_e b p;omega⟩
     refine ⟨aa.1,?_,?_⟩
     · rw [dif_neg (show ¬ ej.val+1=0 by omega),
         dif_neg (show ¬ ej.val+1 < m1_path by clear * - hf_e;omega)]
       by_cases d:ej.val+1 < r - 1
       · rw [dif_pos d]
         have a1:ej.val - m1_path+1 < nx2:=by clear * - hf_e d b p;omega
         have h2:=aa.2.2;rw [dif_pos a1] at h2
         have n:(⟨ej.val+1 - m1_path,by clear * - hf_e d b p;omega⟩:Fin nx2) =
             ⟨ej.val - m1_path+1,a1⟩:=Fin.ext (by dsimp;clear * - hf_e;omega)
         rw [n];exact h2
       · rw [dif_neg d,dif_pos (show ej.val+1=r - 1 by clear * - ej d;omega)]
         have a1 : ¬ ej.val - m1_path+1 < nx2:=by clear * - hf_e d b p;omega
         have h2:=aa.2.2;rw [dif_neg a1] at h2;exact h2
     · rw [dif_neg h0,dif_neg hf_e,dif_pos ej.isLt];exact aa.2.1
private lemma _c1 {d2 d4 d5 L0 m r m2_ones m1_ones m1_path m2_path dist0 self_step : ℕ}
   (ap:2≤ r) (az:r≤ m)
   (z:m2_ones+m1_ones=m - r)
   (g:m1_path+m2_path=r - 1)
   (au:1≤ m1_path)
   (s:self_step≤ dist0) (t:dist0 < L0)
   (c0:Fin m→ ℕ) (a4 : ∀ i:Fin m,r≤ i.val→ c0 i=1)
   {x2 z2:Perm (Fin d2)} {x3 z3:Perm (Fin (d2+1))}
   {x4 z4:Perm (Fin d4)} {x5 z5:Perm (Fin d5)}
   (ι4:Fin (d2+1) ↪ Fin d4) (ι5:Fin d4 ↪ Fin d5)
   (p2 s2:Fin d2) (ones2_2:Fin m2_ones→ Fin d2) (ones1_2:Fin m1_ones→ Fin d2)
   (ah:oL z2 s2=L0) (aw:p2≠ s2) (ad:x2 s2≠ s2)
   (aj:x2 s2=(z2 ^ self_step) s2) (a5:x2 p2=(z2 ^ dist0) s2)
   (a6:z2.SameCycle s2 (x2 p2)) (a7:oL z2 (x2 p2)=L0)
   (l : ∀ j:Fin m2_ones,oL z2 (ones2_2 j)=1 ∧ ¬ z2.SameCycle s2 (ones2_2 j))
   (b : ∀ j:Fin m1_ones,oL z2 (ones1_2 j)=1 ∧ ¬ z2.SameCycle s2 (ones1_2 j) ∧
     x2.SameCycle p2 (ones1_2 j))
   (ak : ∀ v:Fin d2,v≠ p2→ x3 v.succ=(x2 v).succ)
   (u : ∀ v:Fin d2,x2.SameCycle p2 v→ x3.SameCycle 0 v.succ)
   (a0 : ¬ z3.SameCycle 0 (x2 p2).succ)
   (ae:oL z3 (x2 p2).succ=c0 ⟨0,by omega⟩)
   (o : ∀ j < c0 ⟨0,by omega⟩,z3.SameCycle (x2 p2).succ ((z2 ^ (oL z2 (x2 p2) - j)) (x2 p2)).succ)
   (p : ∀ v:Fin d2,¬ z2.SameCycle (x2 p2) v →
     oL z3 v.succ=oL z2 v ∧ ¬ z3.SameCycle 0 v.succ)
   (cs_f cs_x2:List ℕ)
   (af:cs_f=ofFn (fun j:Fin (m1_path - 1) => c0 ⟨j.val+1,by omega⟩))
   (a8:cs_x2=ofFn (fun j:Fin m2_path => c0 ⟨m1_path+j.val,by omega⟩))
   (y:cs_f.length=m1_path - 1) (d:cs_x2.length=m2_path)
   (reps4:Fin cs_f.length→ Fin d4) (tend4:Fin d4)
   (reps5:Fin cs_x2.length→ Fin d5) (tend5:Fin d5)
   (q : ∀ j:Fin cs_f.length,oL z4 (reps4 j)=cs_f[j] ∧ ¬ z4.SameCycle tend4 (reps4 j) ∧
     x4.SameCycle tend4 (reps4 j))
   (x : ∀ v:Fin (d2+1),x3.SameCycle 0 v→ x4.SameCycle tend4 (ι4 v))
   (f : ∀ v:Fin (d2+1),¬ z3.SameCycle 0 v →
     oL z4 (ι4 v)=oL z3 v ∧ ¬ z4.SameCycle tend4 (ι4 v) ∧
     (∀ w:Fin (d2+1),z4.SameCycle (ι4 v) (ι4 w)↔z3.SameCycle v w))
   (a9 : ∀ v:Fin (d2+1),¬ z3.SameCycle 0 (x3 v)→ x4 (ι4 v) = ι4 (x3 v))
   (al:oL z5 tend5=c0 ⟨r - 1,by omega⟩)
   (ag : ∀ j:Fin cs_x2.length,oL z5 (reps5 j)=cs_x2[j])
   (k : ∀ v:Fin d4,x5 (ι5 v) = ι5 (x4 v) ∧
     (∀ w:Fin d4,x5.SameCycle (ι5 v) (ι5 w)↔x4.SameCycle v w))
   (a : ∀ v:Fin d4,¬ z4.SameCycle tend4 v →
     oL z5 (ι5 v)=oL z4 v∧(∀ w:Fin d4,z5.SameCycle (ι5 v) (ι5 w)↔z4.SameCycle v w))
   (e:z5.SameCycle
     (if h:m1_path < r - 1 then reps5 ⟨0,by rw [d];omega⟩ else tend5) (ι5 tend4)) :
   let reps:Fin m→ Fin d5:=fun i =>
     if h0:i.val=0 then ι5 (ι4 (x2 p2).succ)
     else if hf_i:i.val < m1_path then ι5 (reps4 ⟨i.val - 1,by rw [y];omega⟩)
     else if hx2_i:i.val < r - 1 then reps5 ⟨i.val - m1_path,by rw [d];omega⟩
     else if hlast:i.val=r - 1 then tend5
     else if h2:i.val < r+m2_ones then ι5 (ι4 (ones2_2 ⟨i.val - r,by omega⟩).succ)
     else ι5 (ι4 (ones1_2 ⟨i.val - (r+m2_ones),by omega⟩).succ)
   let f_reps:Fin m→ Fin d5:=fun i =>
     if h0:i.val=0 then ι5 (ι4 (x2 p2).succ)
     else if hf_i:i.val < m1_path then ι5 (reps4 ⟨i.val - 1,by rw [y];omega⟩)
     else if hmp:i.val=m1_path then ι5 tend4
     else if h1:r+m2_ones≤ i.val then ι5 (ι4 (ones1_2 ⟨i.val - (r+m2_ones),by omega⟩).succ)
     else ι5 tend4
   (∀ i:Fin m,oL z5 (reps i)=c0 i) ∧
   (∀ i:Fin m,(i.val≤ m1_path∨r+m2_ones≤ i.val) →
     x5.SameCycle (ι5 tend4) (f_reps i)∧z5.SameCycle (reps i) (f_reps i)) ∧
   (dist0+1≤ c0 ⟨0,by omega⟩→ x5 (ι5 (ι4 s2.succ))≠ ι5 (ι4 s2.succ) ∧
     z5.SameCycle (reps ⟨0,by omega⟩) (ι5 (ι4 s2.succ)) ∧
     z5.SameCycle (reps ⟨0,by omega⟩) (x5 (ι5 (ι4 s2.succ)))):=by
 intro reps f_reps;have a1:=f (x2 p2).succ a0;have aa:=a (ι4 (x2 p2).succ) a1.2.1
 have a2:x3.SameCycle 0 (x2 p2).succ:=u (x2 p2) ⟨1,by simp⟩
 refine ⟨?_,?_,?_⟩
 · intro i;dsimp only [reps]
   by_cases h0:i.val=0
   · rw [dif_pos h0,aa.1,a1.1,ae]
     have b0:i=⟨0,by clear * - ap az;omega⟩:=Fin.ext h0
     rw [b0]
   · rw [dif_neg h0]
     by_cases hf_i:i.val < m1_path
     · rw [dif_pos hf_i,(a _ (q _).2.1).1,(q _).1]
       have am:cs_f[i.val - 1]'(by rw [y];clear * - h0 hf_i;omega)=c0 i:=by
         subst af;rw [getElem_ofFn];congr 1;exact Fin.ext (by dsimp;clear * - h0;omega)
       exact am
     · rw [dif_neg hf_i]
       by_cases hx2_i:i.val < r - 1
       · rw [dif_pos hx2_i,ag _]
         have am:cs_x2[i.val - m1_path]'(by rw [d];clear * - hf_i hx2_i g;omega)=c0 i:=by
           subst a8;rw [getElem_ofFn];congr 1;exact Fin.ext (by dsimp;clear * - hf_i;omega)
         exact am
       · rw [dif_neg hx2_i]
         by_cases hlast:i.val=r - 1
         · rw [dif_pos hlast,al];congr 1;exact Fin.ext (by dsimp;exact hlast.symm)
         · rw [dif_neg hlast,a4 i (by clear * - hx2_i hlast ap;omega)]
           by_cases h2:i.val < r+m2_ones
           · rw [dif_pos h2]
             have aq:=p _ (fun h => (l ⟨i.val - r,by clear * - hx2_i hlast h2 ap;omega⟩).2 (a6.trans h))
             have ar:=f _ aq.2;rw [(a _ ar.2.1).1,ar.1,aq.1,(l _).1]
           · rw [dif_neg h2]
             have aq:=p _ (fun h => (b ⟨i.val - (r+m2_ones),by clear * - h2 z i;omega⟩).2.1 (a6.trans h))
             have ar:=f _ aq.2;rw [(a _ ar.2.1).1,ar.1,aq.1,(b _).1]
 · intro i b1;dsimp only [reps,f_reps]
   by_cases h0:i.val=0
   · rw [dif_pos h0,dif_pos h0];exact ⟨((k tend4).2 _).mpr (x _ a2),SameCycle.refl _ _⟩
   · rw [dif_neg h0,dif_neg h0]
     by_cases hf_i:i.val < m1_path
     · rw [dif_pos hf_i,dif_pos hf_i];exact ⟨((k tend4).2 _).mpr (q _).2.2,SameCycle.refl _ _⟩
     · rw [dif_neg hf_i,dif_neg hf_i]
       by_cases hmp:i.val=m1_path
       · rw [dif_pos hmp];refine ⟨SameCycle.refl _ _,?_⟩
         by_cases hx2_i:i.val < r - 1
         · rw [dif_pos hx2_i]
           have av:m1_path < r - 1:=by clear * - hmp hx2_i;omega
           have as:=e;rw [dif_pos av] at as
           have ax:(⟨i.val - m1_path,by rw [d];clear * - hmp hx2_i g;omega⟩:Fin cs_x2.length) =
               ⟨0,by rw [d];clear * - av g;omega⟩ :=
             Fin.ext (by dsimp;clear * - hmp;omega)
           rw [ax];exact as
         · rw [dif_neg hx2_i,dif_pos (show i.val=r - 1 by clear * - hmp hx2_i g;omega)]
           have av : ¬ m1_path < r - 1:=by clear * - hmp hx2_i;omega
           have as:=e;rw [dif_neg av] at as;exact as
       · rw [dif_neg hmp]
         have h1:r+m2_ones≤ i.val:=by clear * - b1 hf_i hmp;omega
         rw [dif_pos h1,dif_neg (show ¬ i.val < r - 1 by clear * - h1 ap;omega),
           dif_neg (show ¬ i.val=r - 1 by clear * - h1 ap;omega),
           dif_neg (show ¬ i.val < r+m2_ones by clear * - h1;omega)]
         have ay:x3.SameCycle 0 (ones1_2 ⟨i.val - (r+m2_ones),by clear * - h1 z i;omega⟩).succ :=
           u _ (b _).2.2
         exact ⟨((k tend4).2 _).mpr (x _ ay),SameCycle.refl _ _⟩
 · intro ai
   have a3:z3.SameCycle (x2 p2).succ s2.succ:=by
     have h1:=o dist0 (by clear * - ai;omega)
     have an:(z2 ^ (oL z2 (x2 p2) - dist0)) (x2 p2)=s2:=by
       rw [a7,a5,← Perm.mul_apply,← pow_add,
         show L0 - dist0+dist0=L0 by clear * - t;omega,← ah]
       exact (_A z2 s2).1
     rw [an] at h1;exact h1
   have n:z3.SameCycle (x2 p2).succ (x2 s2).succ:=by
     have h1:=o (dist0 - self_step) (by clear * - ai s;omega)
     have an:(z2 ^ (oL z2 (x2 p2) - (dist0 - self_step))) (x2 p2)=x2 s2:=by
       rw [a7,a5,← Perm.mul_apply,← pow_add,
         show L0 - (dist0 - self_step)+dist0=self_step+L0 by clear * - s t;omega,
         pow_add,Perm.mul_apply,← ah,(_A z2 s2).1,aj]
     rw [an] at h1;exact h1
   have ab:x3 s2.succ=(x2 s2).succ:=ak s2 aw.symm
   have ac : ¬ z3.SameCycle 0 (x3 s2.succ):=fun h => by
     rw [ab] at h;exact a0 (h.trans n.symm)
   have ao:x5 (ι5 (ι4 s2.succ)) = ι5 (ι4 (x2 s2).succ):=by
     rw [(k _).1,a9 s2.succ ac,ab]
   dsimp only [reps]
   have h0:((⟨0,by clear * - ap az;omega⟩:Fin m).val)=0:=rfl
   rw [dif_pos h0,ao]
   exact ⟨fun h => ad (Fin.succ_injective _ (ι4.injective (ι5.injective h))),
     (aa.2 _).mpr ((a1.2.2 _).mpr a3),
     (aa.2 _).mpr ((a1.2.2 _).mpr n)⟩
private lemma _c7 {d2 d4 d5 L0 m r m2_ones m1_ones m2_path : ℕ}
   (hr2:2≤ r) (hrm:r≤ m) (c0:Fin m→ ℕ)
   {z2:Perm (Fin d2)} {z3:Perm (Fin (d2+1))} {z4:Perm (Fin d4)} {z5:Perm (Fin d5)}
   (cs_f cs_x2:List ℕ)
   (b:ofFn c0=[c0 ⟨0,by omega⟩] ++ cs_f ++ cs_x2 ++ [c0 ⟨r - 1,by omega⟩] ++
     List.replicate (m2_ones+m1_ones) 1)
   (h:fullCycleType z2=L0::ₘMultiset.replicate (m2_ones+m1_ones) 1)
   (a:fullCycleType z3+{L0}=fullCycleType z2+{c0 ⟨0,by omega⟩,L0+1 - c0 ⟨0,by omega⟩})
   (d:fullCycleType z4+{L0+1 - c0 ⟨0,by omega⟩} =
     fullCycleType z3+((cs_x2.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path)::ₘ(cs_f:Multiset ℕ)))
   (e:fullCycleType z5+{cs_x2.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path} =
     fullCycleType z4+(c0 ⟨r - 1,by omega⟩::ₘ(cs_x2:Multiset ℕ))) :
   fullCycleType z5=Finset.univ.val.map c0:=by
 rw [_U,b];rw [h] at a
 have f:({c0 ⟨0,by omega⟩,L0+1 - c0 ⟨0,by omega⟩}:Multiset ℕ) =
     {c0 ⟨0,by omega⟩}+{L0+1 - c0 ⟨0,by omega⟩}:=by
   rw [insert_eq_cons,← _a];ac_rfl
 rw [f] at a
 have i:fullCycleType z3={c0 ⟨0,by omega⟩}+{L0+1 - c0 ⟨0,by omega⟩} +
     Multiset.replicate (m2_ones+m1_ones) 1:=by
   have h1:fullCycleType z3+{L0}=({c0 ⟨0,by omega⟩}+{L0+1 - c0 ⟨0,by omega⟩} +
         Multiset.replicate (m2_ones+m1_ones) 1)+{L0}:=by
     rw [a,← _a];ac_rfl
   exact add_right_cancel h1
 have j:fullCycleType z4={c0 ⟨0,by omega⟩} +
     {cs_x2.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path} +
     (cs_f:Multiset ℕ)+Multiset.replicate (m2_ones+m1_ones) 1:=by
   rw [i] at d
   have h1:fullCycleType z4+{L0+1 - c0 ⟨0,by omega⟩} =
       ({c0 ⟨0,by omega⟩}+{cs_x2.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path} +
         (cs_f:Multiset ℕ)+Multiset.replicate (m2_ones+m1_ones) 1) +
         {L0+1 - c0 ⟨0,by omega⟩}:=by
     rw [d,← _a];ac_rfl
   exact add_right_cancel h1
 have g:fullCycleType z5={c0 ⟨0,by omega⟩}+{c0 ⟨r - 1,by omega⟩} +
     (cs_f:Multiset ℕ)+(cs_x2:Multiset ℕ)+Multiset.replicate (m2_ones+m1_ones) 1:=by
   rw [j] at e
   have h1:fullCycleType z5+{cs_x2.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path} =
       ({c0 ⟨0,by omega⟩}+{c0 ⟨r - 1,by omega⟩} +
         (cs_f:Multiset ℕ)+(cs_x2:Multiset ℕ)+Multiset.replicate (m2_ones+m1_ones) 1) +
         {cs_x2.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path}:=by
     rw [e,← _a];ac_rfl
   exact add_right_cancel h1
 rw [g]
 have h1:(([c0 ⟨0,by omega⟩] ++ cs_f ++ cs_x2 ++ [c0 ⟨r - 1,by omega⟩] ++
     List.replicate (m2_ones+m1_ones) 1:List ℕ):Multiset ℕ) =
     {c0 ⟨0,by omega⟩}+(cs_f:Multiset ℕ)+(cs_x2:Multiset ℕ) +
       {c0 ⟨r - 1,by omega⟩}+Multiset.replicate (m2_ones+m1_ones) 1:=by
   simp only [← Multiset.coe_add,Multiset.coe_singleton,Multiset.coe_replicate]
 rw [h1];ac_rfl
private lemma _bv {d2 L0 f2 k2 s m r m2_ones m1_ones m1_path m2_path dist0 self_step : ℕ}
   {x2 y2 z2:Perm (Fin d2)} (b1:x2 * y2 * z2=1) (bb:Transitive x2 y2 z2)
   (bc:fullCycleType x2=f2::ₘ(Multiset.replicate k2 2+Multiset.replicate s 1))
   (b2:fullCycleType y2={d2})
   (bd:fullCycleType z2=L0::ₘMultiset.replicate (m2_ones+m1_ones) 1)
   (p2 s2:Fin d2) (ones2_2:Fin m2_ones→ Fin d2) (ones1_2:Fin m1_ones→ Fin d2)
   (au:oL z2 s2=L0) (ai:oL x2 p2=f2)
   (aj:self_step≤ dist0) (ak:dist0 < L0)
   (be:p2≠ s2) (ao:x2 s2≠ s2)
   (aw:x2 s2=(z2 ^ self_step) s2) (al:x2 p2=(z2 ^ dist0) s2)
   (u : ∀ j:Fin m2_ones,oL z2 (ones2_2 j)=1 ∧ ¬ z2.SameCycle s2 (ones2_2 j))
   (a0 : ∀ j:Fin m1_ones,oL z2 (ones1_2 j)=1 ∧ ¬ z2.SameCycle s2 (ones1_2 j) ∧
     x2.SameCycle p2 (ones1_2 j))
   (a3 : ∀ j1 j2:Fin m2_ones,j1≠ j2→ ¬ z2.SameCycle (ones2_2 j1) (ones2_2 j2))
   (a4 : ∀ j1 j2:Fin m1_ones,j1≠ j2→ ¬ z2.SameCycle (ones1_2 j1) (ones1_2 j2))
   (ap : ∀ j1:Fin m2_ones,∀ j2:Fin m1_ones,¬ z2.SameCycle (ones2_2 j1) (ones1_2 j2))
   (b3:2≤ r) (b4:r≤ m)
   (t:m2_ones+m1_ones=m - r)
   (o:m1_path+m2_path=r - 1)
   (f:1≤ m1_path)
   (c0:Fin m→ ℕ)
   (af : ∀ i:Fin m,1≤ c0 i)
   (a8 : ∀ i:Fin m,r≤ i.val→ c0 i=1)
   (ax : ∀ i:Fin m,0 < m2_path→ m1_path≤ i.val→ i.val < r→ 2≤ c0 i)
   (aq:(∑ i:Fin r,c0 ⟨i.val,by omega⟩)=L0+m1_path+2 * m2_path) :
   let D:=d2+m1_path+2 * m2_path
   ∃ (x y z:Perm (Fin D)) (reps:Fin m→ Fin D)
     (self_dart f_anchor:Fin D) (f_reps:Fin m→ Fin D)
     (edges:Fin (r - 1)→ Fin D),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(f2+m1_path) ::ₘ
       (Multiset.replicate (k2+m2_path) 2+Multiset.replicate s 1) ∧
     fullCycleType y={D} ∧
     fullCycleType z=Finset.univ.val.map c0 ∧
     (∀ i:Fin m,oL z (reps i)=c0 i) ∧
     (∀ i j:Fin m,i≠ j→ ¬ z.SameCycle (reps i) (reps j)) ∧
     oL x f_anchor=f2+m1_path ∧
     (∀ i:Fin m,(i.val≤ m1_path∨r+m2_ones≤ i.val) →
       x.SameCycle f_anchor (f_reps i)∧z.SameCycle (reps i) (f_reps i)) ∧
     (∀ e:Fin (r - 1),x (edges e)≠ edges e ∧
       z.SameCycle (reps ⟨e.val+1,by omega⟩) (edges e) ∧
       z.SameCycle (reps ⟨e.val,by omega⟩) (x (edges e))) ∧
     (dist0+1≤ c0 ⟨0,by omega⟩→ x self_dart≠ self_dart ∧
       z.SameCycle (reps ⟨0,by omega⟩) self_dart ∧
       z.SameCycle (reps ⟨0,by omega⟩) (x self_dart)):=by
 intro D
 let q:List ℕ := ofFn (fun j:Fin (m1_path - 1) => c0 ⟨j.val+1,by omega⟩)
 let b:List ℕ := ofFn (fun j:Fin m2_path => c0 ⟨m1_path+j.val,by omega⟩)
 rcases _bA b3 b4 t o f c0 af a8 ax aq with
   ⟨as,ae,an,ah,ad,n,a6⟩
 have g:q.length=m1_path - 1:=by simp [q]
 have a:b.length=m2_path:=by simp [b]
 have a5:z2.SameCycle s2 (x2 p2):=by rw [al];exact _q rfl
 have a1:oL z2 (x2 p2)=L0:=by rw [← _b a5,au]
 rcases _av b1 bb p2 (c0 ⟨0,by omega⟩) (af _)
     (by rw [a1];exact ad) with
   ⟨h3_mul,h3_tr,h3_x0,_,h3_xne,h3_fx,h3_fy,h3_fz,h3_oLx0,_,h3_xsame,_,
     _,_,_,_,h3_ns0q,h3_oLz0,h3_oLzq,_,h3_z1keep,_,h3_zother⟩
 set x3:=_u x2 * swap p2.succ (0:Fin (d2+1))
 set y3:=_u y2 * swap ((z2 ^ (oL z2 (x2 p2)+1 - c0 ⟨0,by omega⟩)) (x2 p2)).succ (0:Fin (d2+1))
 set z3:=swap ((z2 ^ (oL z2 (x2 p2)+1 - c0 ⟨0,by omega⟩)) (x2 p2)).succ (0:Fin (d2+1)) *
   swap (z2 (x2 p2)).succ (0:Fin (d2+1)) * _u z2
 have bf:fullCycleType y3={d2+1}:=by
   rw [_f b2 _,b2] at h3_fy
   have h2:fullCycleType y3+{d2}={d2+1}+{d2}:=by simpa [add_comm] using h3_fy
   exact add_right_cancel h2
 have ay:oL z3 0+q.length =
     q.sum+(b.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path):=by
   rw [h3_oLz0,a1,g]
   have bm:c0 ⟨0,by omega⟩+q.sum+b.sum+c0 ⟨r - 1,by omega⟩ =
       L0+m1_path+2 * m2_path:=ae
   have bg:1≤ b.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path:=n
   clear * - bm ad f bg;omega
 rcases _bU h3_mul h3_tr bf (0:Fin (d2+1))
     q (b.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path) an n ay with
   ⟨x4,y4,z4,ι4,reps4,edges4,tend4,h4_mul,h4_tr,h4_fx,h4_fy,h4_fz,h4_oLx,h4_oLz,
     h4_reps,h4_disj,h4_edges,h4_rep0,h4_elast,h4_nil,h4_xsame,h4_zother,h4_xpres⟩
 have ar:oL z4 tend4+2 * b.length=b.sum+c0 ⟨r - 1,by omega⟩:=by
   rw [h4_oLz,a]
   have bg:1≤ b.sum+c0 ⟨r - 1,by omega⟩ - 2 * m2_path:=n
   clear * - bg;omega
 rcases _bM h4_mul h4_tr h4_fy tend4 b (c0 ⟨r - 1,by omega⟩)
     ah a6 ar with
   ⟨x5,y5,z5,ι5,reps5,edges5,tend5,h5_mul,h5_tr,h5_fx,h5_fy,h5_fz,h5_oLz,
     h5_reps,h5_disj,h5_edges,h5_rep0,h5_nil,h5_xall,h5_zother⟩
 have bh:fullCycleType x5=(f2+m1_path) ::ₘ
     (Multiset.replicate (k2+m2_path) 2+Multiset.replicate s 1):=by
   rw [h5_fx,a];rw [ai] at h3_fx;rw [h3_oLx0,ai] at h4_fx
   conv_rhs at h4_fx => rw [g]
   have bi:fullCycleType x3=(f2+1)::ₘ(Multiset.replicate k2 2+Multiset.replicate s 1):=by
     rw [bc] at h3_fx
     have h1:fullCycleType x3+{f2} =
         ((f2+1)::ₘ(Multiset.replicate k2 2+Multiset.replicate s 1))+{f2}:=by
       rw [h3_fx,← _a,← _a];ac_rfl
     exact add_right_cancel h1
   have bj:fullCycleType x4=(f2+m1_path)::ₘ(Multiset.replicate k2 2+Multiset.replicate s 1):=by
     rw [bi] at h4_fx
     have h1:fullCycleType x4+{f2+1} =
         ((f2+m1_path)::ₘ(Multiset.replicate k2 2+Multiset.replicate s 1))+{f2+1}:=by
       rw [h4_fx,show f2+1+(m1_path - 1)=f2+m1_path by clear * - f;omega,
         ← _a,← _a];ac_rfl
     exact add_right_cancel h1
   rw [bj,replicate_add,← _a,← _a];ac_rfl
 have bk:fullCycleType z5=Finset.univ.val.map c0:=by
   rw [a1] at h3_fz;rw [h3_oLz0,a1] at h4_fz;rw [h4_oLz] at h5_fz;exact _c7 b3 b4 c0 q b as bd h3_fz h4_fz h5_fz
 have am:=h4_zother (x2 p2).succ h3_ns0q;have ag : ∀ j:Fin q.length,¬ z4.SameCycle tend4 (reps4 j):=fun j => (h4_reps j).2.1
 have p:z5.SameCycle
     (if h:m1_path < r - 1 then reps5 ⟨0,by rw [a];omega⟩ else tend5) (ι5 tend4):=by
   by_cases ba:m1_path < r - 1
   · rw [dif_pos ba];exact h5_rep0 (by rw [a];clear * - ba o;omega)
   · rw [dif_neg ba]
     have bl:b=[]:=List.eq_nil_of_length_eq_zero (by rw [a];clear * - ba o;omega)
     rw [h5_nil bl]
 have a9 : ∀ j:Fin m2_ones,¬ z3.SameCycle 0 (ones2_2 j).succ ∧
     ¬ z3.SameCycle (x2 p2).succ (ones2_2 j).succ ∧
     (∀ w:Fin d2,z3.SameCycle (ones2_2 j).succ w.succ↔z2.SameCycle (ones2_2 j) w):=fun j => by
   have ho:=h3_zother _ (fun h => (u j).2 (a5.trans h));exact ⟨ho.2.1,ho.2.2.1,ho.2.2.2.1⟩
 have aa : ∀ j:Fin m1_ones,¬ z3.SameCycle 0 (ones1_2 j).succ ∧
     ¬ z3.SameCycle (x2 p2).succ (ones1_2 j).succ ∧
     (∀ w:Fin d2,z3.SameCycle (ones1_2 j).succ w.succ↔z2.SameCycle (ones1_2 j) w):=fun j => by
   have ho:=h3_zother _ (fun h => (a0 j).2.1 (a5.trans h));exact ⟨ho.2.1,ho.2.2.1,ho.2.2.2.1⟩
 let k:Fin m→ Fin (d2+1+q.length+2 * b.length):=fun i =>
   if h0:i.val=0 then ι5 (ι4 (x2 p2).succ)
   else if hf_i:i.val < m1_path then ι5 (reps4 ⟨i.val - 1,by rw [g];omega⟩)
   else if hx2_i:i.val < r - 1 then reps5 ⟨i.val - m1_path,by rw [a];omega⟩
   else if hlast:i.val=r - 1 then tend5
   else if h2:i.val < r+m2_ones then ι5 (ι4 (ones2_2 ⟨i.val - r,by omega⟩).succ)
   else ι5 (ι4 (ones1_2 ⟨i.val - (r+m2_ones),by omega⟩).succ)
 let ab:Fin m→ Fin (d2+1+q.length+2 * b.length):=fun i =>
   if h0:i.val=0 then ι5 (ι4 (x2 p2).succ)
   else if hf_i:i.val < m1_path then ι5 (reps4 ⟨i.val - 1,by rw [g];omega⟩)
   else if hmp:i.val=m1_path then ι5 tend4
   else if h1:r+m2_ones≤ i.val then ι5 (ι4 (ones1_2 ⟨i.val - (r+m2_ones),by omega⟩).succ)
   else ι5 tend4
 let d:Fin (r - 1)→ Fin (d2+1+q.length+2 * b.length):=fun ej =>
   if h0:ej.val=0 then ι5 (ι4 0)
   else if hf_e:ej.val < m1_path then ι5 (edges4 ⟨ej.val - 1,by rw [g];omega⟩)
   else edges5 ⟨ej.val - m1_path,by rw [a];omega⟩
 have ac : ∀ i j:Fin m,i≠ j→ ¬ z5.SameCycle (k i) (k j) :=
   _c6 b3 b4 t o f g a ι4 ι5 (x2 p2) ones2_2 ones1_2
     reps4 tend4 reps5 tend5 a3 a4 ap a9 aa
     ag h4_disj (fun v hv => ⟨(h4_zother v hv).2.1,(h4_zother v hv).2.2.1,(h4_zother v hv).2.2.2⟩)
     ⟨am.2.1,am.2.2.1,am.2.2.2⟩ (fun j => (h5_reps j).2) h5_disj
     (fun v hv => ⟨(h5_zother v hv).2.1,(h5_zother v hv).2.2.1,(h5_zother v hv).2.2.2⟩)
 have b5:x4 (ι4 0) = ι4 (x2 p2).succ:=by
   have h:=h4_xpres 0 (by rw [h3_x0];exact h3_ns0q)
   rw [h3_x0] at h;exact h
 have l : ∀ ej:Fin (r - 1),x5 (d ej)≠ d ej ∧
     z5.SameCycle (k ⟨ej.val+1,by omega⟩) (d ej) ∧
     z5.SameCycle (k ⟨ej.val,by omega⟩) (x5 (d ej)) :=
   _c0 b3 b4 t o f g a ι4 ι5 (x2 p2) ones2_2 ones1_2
     reps4 edges4 tend4 reps5 edges5 tend5 b5 ag h4_edges h4_rep0 h4_elast
     (fun h => h4_nil (List.eq_nil_of_length_eq_zero h)) h5_edges (fun v => (h5_xall v).1)
     (fun v hv => (h5_zother v hv).2.2.2) p
 rcases _c1 b3 b4 t o f aj ak c0 a8
     ι4 ι5 p2 s2 ones2_2 ones1_2 au be ao aw al a5 a1
     u a0 h3_xne (fun v hv => (h3_xsame v hv).1) h3_ns0q h3_oLzq h3_z1keep
     (fun v hv => ⟨(h3_zother v hv).1,(h3_zother v hv).2.1⟩) q b rfl rfl g a
     reps4 tend4 reps5 tend5 h4_reps h4_xsame
     (fun v hv => ⟨(h4_zother v hv).1,(h4_zother v hv).2.1,(h4_zother v hv).2.2.2⟩) h4_xpres
     h5_oLz (fun j => (h5_reps j).1) (fun v => ⟨(h5_xall v).1,(h5_xall v).2.2⟩)
     (fun v hv => ⟨(h5_zother v hv).1,(h5_zother v hv).2.2.2⟩) p with
   ⟨h5_raw_oL,h5_raw_freps,h5_raw_self⟩
 have az:d2+1+q.length+2 * b.length=D:=by
   rw [g,a];dsimp only [D];clear * - f;omega
 rcases _z az h5_mul h5_tr with
   ⟨b0,b6,b7,b8,b9,a7,a2,av⟩
 set e:=finCongr az
 refine ⟨e.permCongr x5,e.permCongr y5,e.permCongr z5,
   fun i => e (k i),e (ι5 (ι4 s2.succ)),e (ι5 tend4),
   fun i => e (ab i),fun ej => e (d ej),
   b0,b6,by rw [b7,bh],by rw [b8,h5_fy,az],by rw [b9,bk],
   fun i => by rw [(av _).2.2,h5_raw_oL i],
   fun i j hij h => ac i j hij ((a2 _ _).2.2.mp h),
   by rw [(av _).1,(h5_xall tend4).2.1,h4_oLx,h3_oLx0,ai,g];clear * - f;omega,
   fun i hok => ⟨(a2 _ _).1.mpr (h5_raw_freps i hok).1,(a2 _ _).2.2.mpr (h5_raw_freps i hok).2⟩,
   fun ej => ⟨by rw [(a7 _).1];exact fun h => (l ej).1 (e.injective h),
     (a2 _ _).2.2.mpr (l ej).2.1,
     by rw [(a7 _).1];exact (a2 _ _).2.2.mpr (l ej).2.2⟩,
   fun hprot => ⟨by rw [(a7 _).1];exact fun h => (h5_raw_self hprot).1 (e.injective h),
     (a2 _ _).2.2.mpr (h5_raw_self hprot).2.1,
     by rw [(a7 _).1];exact (a2 _ _).2.2.mpr (h5_raw_self hprot).2.2⟩⟩
private lemma _bc {h s f0 k0 m r m2_ones m1_ones m1_path m2_path : ℕ}
   (hh:1≤ h) (as:1≤ f0) (aa:f0+k0=2 * h+1)
   (au:1≤ r) (ab:r≤ m)
   (n:m2_ones+m1_ones=m - r)
   (d:m1_path+m2_path=r - 1)
   (u:0 < m2_path→ 1≤ m1_path)
   (c0:Fin m→ ℕ)
   (v : ∀ i:Fin m,1≤ c0 i)
   (k : ∀ i:Fin m,r≤ i.val→ c0 i=1)
   (a4 : ∀ i:Fin m,0 < m2_path→ m1_path≤ i.val→ i.val < r→ 2≤ c0 i)
   (g:(∑ i:Fin r,c0 ⟨i.val,by omega⟩) =
     (f0+2 * k0+s)+m2_ones+m1_path+2 * m2_path) :
   let d0:=f0+2 * k0+s;let dist0:=if f0=1 then 3 else if f0 % 2=1 then 2 else 3;let D:=d0+2 * m2_ones+m1_ones+m1_path+2 * m2_path
   ∃ (x y z:Perm (Fin D)) (reps:Fin m→ Fin D)
     (self_dart f_anchor:Fin D) (f_reps:Fin m→ Fin D)
     (edges:Fin (r - 1)→ Fin D),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(f0+m1_ones+m1_path) ::ₘ
       (Multiset.replicate (k0+m2_ones+m2_path) 2+Multiset.replicate s 1) ∧
     fullCycleType y={D} ∧
     fullCycleType z=Finset.univ.val.map c0 ∧
     (∀ i:Fin m,oL z (reps i)=c0 i) ∧
     (∀ i j:Fin m,i≠ j→ ¬ z.SameCycle (reps i) (reps j)) ∧
     oL x f_anchor=f0+m1_ones+m1_path ∧
     (∀ i:Fin m,(i.val≤ m1_path∨r+m2_ones≤ i.val) →
       x.SameCycle f_anchor (f_reps i)∧z.SameCycle (reps i) (f_reps i)) ∧
     (∀ e:Fin (r - 1),x (edges e)≠ edges e ∧
       z.SameCycle (reps ⟨e.val+1,by omega⟩) (edges e) ∧
       z.SameCycle (reps ⟨e.val,by omega⟩) (x (edges e))) ∧
     (dist0+1≤ c0 ⟨0,by omega⟩→ x self_dart≠ self_dart ∧
       z.SameCycle (reps ⟨0,by omega⟩) self_dart ∧
       z.SameCycle (reps ⟨0,by omega⟩) (x self_dart)):=by
 intro d0 dist0 D;let a:=if f0=1 then 2 else if f0 % 2=1 then 1 else 2
 have f:a≤ dist0:=by
   dsimp only [a,dist0]
   by_cases h1:f0=1
   · simp only [h1,ite_true];omega
   · by_cases h2:f0 % 2=1
     · simp only [h1,h2,ite_false,ite_true];omega
     · simp only [h1,h2,ite_false];omega
 rcases _cp (s:=s) hh as aa with
   ⟨x0,y0,z0,p0,s0,ag,al,am,an,ao,a2,ap,a0,a7,a8,b⟩
 have ac:fullCycleType x0=f0::ₘ(Multiset.replicate k0 2+Multiset.replicate s 1):=by
   rw [am]
   by_cases ar:f0=1
   · simp only [ar,ite_true,replicate_succ 1 s,← _a];ac_rfl
   · simp only [ar,ite_false]
 rcases _bS ag al an ao p0 s0 dist0 a f (by clear * - b;omega)
     ap a0 a7 a8 m2_ones with
   ⟨x1,y1,z1,p1,s1,ones2_1,hxyz1,htr1,hfx1,hfy1,hfz1,hoLz1,hoLp1,hne1,hxself1,
     hstep1,hdist1,hones2_oL1,hones2_disj1⟩
 rcases _bR hxyz1 htr1 hfy1 hfz1 p1 s1 ones2_1 hoLz1 hones2_oL1 hones2_disj1
     dist0 a f (by clear * - b;omega) hne1 hxself1 hstep1 hdist1 m1_ones with
   ⟨x2,y2,z2,p2,s2,ones2_2,ones1_2,hxyz2,htr2,hfx2,hfy2,hfz2,hoLz2,hoLp2,hne2,
     hxself2,hstep2,hdist2,hones2_oL2,hones1_oL2,hones2_disj2,hones1_disj2,hcross2⟩
 have a1:fullCycleType x2 =
     (f0+m1_ones)::ₘ(Multiset.replicate (k0+m2_ones) 2+Multiset.replicate s 1):=by
   rw [hoLp1,a2] at hfx2;rw [hfx1,ac] at hfx2
   have h1:fullCycleType x2+{f0} =
       ((f0+m1_ones)::ₘ(Multiset.replicate (k0+m2_ones) 2+Multiset.replicate s 1))+{f0}:=by
     rw [hfx2,replicate_add,← _a,← _a];ac_rfl
   exact add_right_cancel h1
 have o:oL x2 p2=f0+m1_ones:=by rw [hoLp2,hoLp1,a2]
 by_cases q:r=1
 · subst q
   have p:m1_path=0:=by clear * - d;omega
   have a5:m2_path=0:=by clear * - d;omega
   have ad:c0 ⟨0,by clear * - ab;omega⟩=d0+m2_ones:=by
     have ae:(∑ i:Fin 1,c0 ⟨i.val,by clear * - ab i;omega⟩)=c0 ⟨0,by clear * - ab;omega⟩:=by simp
     rw [ae] at g;dsimp only [d0];clear * - g p a5;omega
   rcases _bH hxyz2 htr2 a1 hfy2 hfz2 p2 s2 ones2_2 ones1_2 hoLz2 o
       hxself2 hstep2 hdist2 hones2_oL2 hones1_oL2 hones2_disj2 hones1_disj2 hcross2
       ab n c0 ad k with
     ⟨x,y,z,reps,self_d,fa,freps,edges,hmul,htr,hfx,hfy,hfz,
       hroL,hrdisj,hfaoL,hfreps,hedges,hself⟩
   have a6:d0+2 * m2_ones+m1_ones=D:=by dsimp only [D];clear * - p a5;omega
   rcases _z a6 hmul htr with ⟨a9,ah,ai,aj,ak,t,l,a3⟩;set e:=finCongr a6
   refine ⟨e.permCongr x,e.permCongr y,e.permCongr z,
     fun i => e (reps i),e self_d,e fa,fun i => e (freps i),fun ej => e (edges ej),
     a9,ah,by rw [ai,hfx,p,a5,add_zero,add_zero],
     by rw [aj,hfy,a6],by rw [ak,hfz],
     fun i => by rw [(a3 _).2.2,hroL i],
     fun i j hij h => hrdisj i j hij ((l _ _).2.2.mp h),
     by rw [(a3 _).1,hfaoL,p,add_zero],
     fun i hok => by
       rw [p] at hok
       exact ⟨(l _ _).1.mpr (hfreps i hok).1,(l _ _).2.2.mpr (hfreps i hok).2⟩,
     fun ej => ej.elim0,
     fun hprot => ⟨by rw [(t _).1];exact fun h => (hself hprot).1 (e.injective h),
       (l _ _).2.2.mpr (hself hprot).2.1,
       by rw [(t _).1];exact (l _ _).2.2.mpr (hself hprot).2.2⟩⟩
 · have aq:2≤ r:=by clear * - au q;omega
   have w:1≤ m1_path:=by
     by_cases af:m2_path=0
     · clear * - aq d af;omega
     · exact u (by clear * - af;omega)
   exact _bv hxyz2 htr2 a1 hfy2 hfz2 p2 s2 ones2_2 ones1_2 hoLz2 o
     f (by clear * - b;omega) hne2 hxself2 hstep2 hdist2
     hones2_oL2 hones1_oL2 hones2_disj2 hones1_disj2 hcross2
     aq ab n d w c0 v k a4 g
private lemma _b2 {d h f k s W b2 u f0 k0 m r m2_ones m1_ones m1_path m2_path t0 : ℕ}
   {c:Multiset ℕ}
   (hh:1≤ h) (as:1≤ f0) (aa:f0+k0=2 * h+1)
   (ao:1≤ r) (ap:r≤ m)
   (v:m2_ones+m1_ones=m - r)
   (w:m1_path+m2_path=r - 1)
   (a0:0 < m2_path→ 1≤ m1_path)
   (c0 u2_p u1_p:Fin m→ ℕ) (ws:Fin (r - 1)→ ℕ)
   (a1 : ∀ i:Fin m,1≤ c0 i)
   (n : ∀ i:Fin m,r≤ i.val→ c0 i=1)
   (a5 : ∀ i:Fin m,0 < m2_path→ m1_path≤ i.val→ i.val < r→ 2≤ c0 i)
   (a2:(∑ i:Fin r,c0 ⟨i.val,by omega⟩) =
     (f0+2 * k0+s)+m2_ones+m1_path+2 * m2_path)
   (o:0 < t0→ (if f0=1 then 3 else if f0 % 2=1 then 2 else 3)+1≤ c0 ⟨0,by omega⟩)
   (a6 : ∀ i:Fin m,0 < u1_p i→ i.val≤ m1_path∨r+m2_ones≤ i.val)
   (ab:f0+m1_ones+m1_path+(∑ i:Fin m,u1_p i)=f)
   (ac:k0+m2_ones+m2_path+t0+(∑ j:Fin (r - 1),ws j)+(∑ i:Fin m,u2_p i)=k)
   (ad:(f0+2 * k0+s)+2 * m2_ones+m1_ones+m1_path+2 * m2_path +
     (∑ i:Fin m,u2_p i)=W)
   (a7:t0+(∑ j:Fin (r - 1),ws j)=b2)
   (ae:(∑ i:Fin m,u2_p i)+(∑ i:Fin m,u1_p i)=u)
   (aq:(f0+2 * k0+s)+2 * m2_ones+m1_ones+m1_path+2 * m2_path+2 * t0 +
     2 * (∑ j:Fin (r - 1),ws j)+2 * (∑ i:Fin m,u2_p i)+(∑ i:Fin m,u1_p i)=d)
   (af:c=Finset.univ.val.map (fun i:Fin m =>
     c0 i+(if i.val=0 then 2 * t0 else 0) +
     (if h1:0 < i.val∧i.val < r then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < r - 1 then ws ⟨i.val,by omega⟩ else 0) +
     2 * u2_p i+u1_p i)) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z=c:=by
 let D:=(f0+2 * k0+s)+2 * m2_ones+m1_ones+m1_path+2 * m2_path;let a:=f0+m1_ones+m1_path;let a3:Fin m→ Prop:=fun i => i.val≤ m1_path∨r+m2_ones≤ i.val
 rcases _bc hh as aa ao ap v w a0
     c0 a1 n a5 a2 with
   ⟨x0,y0,z0,reps0,self0,fa0,freps0,edges0,hxyz0,htr0,hfx0,hfy0,hfz0,
     hreps0_oL,hreps0_disj,hfa0_oL,hfreps0,hedges0,hself0⟩
 have p : ∀ i:Fin m,oL y0 (reps0 i)=D∧y0.SameCycle (reps0 ⟨0,by omega⟩) (reps0 i) :=
   fun i => ⟨_f hfy0 _,
     _a6 hfy0 _ _⟩
 rcases _bu hxyz0 htr0 ao ap c0 reps0 hfz0 hreps0_oL hreps0_disj p
     fa0 hfa0_oL a3 freps0 hfreps0 edges0 hedges0 self0 t0 (fun ht => hself0 (o ht)) with
   ⟨x1,y1,z1,reps1,fa1,freps1,edges1,hxyz1,htr1,hfx1,hfy1,hfz1,
     hreps1_oL,hreps1_disj,hreps1_y,hfa1_oL,hfreps1,hedges1⟩
 let q:Fin m→ ℕ := fun i => c0 i+if i.val=0 then 2 * t0 else 0
 rcases _be hxyz1 htr1 ao ap q reps1 hfz1 hreps1_oL hreps1_disj
     hreps1_y fa1 hfa1_oL a3 freps1 hfreps1 edges1 hedges1 ws (r - 1) (le_refl _) with
   ⟨x2,y2,z2,reps2,fa2,freps2,_,hxyz2,htr2,hfx2,hfy2,hfz2,
     hreps2_oL,hreps2_disj,hreps2_y,hfa2_oL,hfreps2,_⟩
 let t:Fin m→ ℕ := fun i => q i +
   (if h1:0 < i.val∧i.val≤ r - 1 then ws ⟨i.val - 1,by omega⟩ else 0) +
   (if h2:i.val < r - 1 then ws ⟨i.val,by omega⟩ else 0)
 rcases _bO hxyz2 htr2 (by omega) t reps2 hfz2 hreps2_oL hreps2_disj
     hreps2_y fa2 hfa2_oL a3 freps2 hfreps2 u2_p m (le_refl _) with
   ⟨x3,y3,z3,reps3,fa3,freps3,hxyz3,htr3,hfx3,hfy3,hfz3,
     hreps3_oL,hreps3_disj,_,hfa3_oL,hfreps3⟩
 let a4:Fin m→ ℕ := fun i => t i+if i.val < m then 2 * u2_p i else 0
 rcases _bP hxyz3 htr3 a4 reps3 hfz3 hreps3_oL hreps3_disj
     fa3 hfa3_oL a3 freps3 hfreps3 u1_p a6 m (le_refl _) with
   ⟨x4,y4,z4,_,_,_,hxyz4,htr4,hfx4,hfy4,hfz4,_,_,_,_⟩
 have b:(∑ j:Fin (r - 1),if j.val < r - 1 then ws j else 0) = ∑ j:Fin (r - 1),ws j:=by
   congr 1;funext j;rw [if_pos j.isLt]
 have g:(∑ j:Fin m,if j.val < m then u2_p j else 0) = ∑ j:Fin m,u2_p j:=by
   congr 1;funext j;rw [if_pos j.isLt]
 have l:(∑ j:Fin m,if j.val < m then u1_p j else 0) = ∑ j:Fin m,u1_p j:=by
   congr 1;funext j;rw [if_pos j.isLt]
 have ag:D+2 * t0+2 * (∑ j:Fin (r - 1),if j.val < r - 1 then ws j else 0) +
     2 * (∑ j:Fin m,if j.val < m then u2_p j else 0) +
     (∑ j:Fin m,if j.val < m then u1_p j else 0)=d:=by
   rw [b,g,l];dsimp only [D];omega
 rcases _z ag hxyz4 htr4 with ⟨a9,ak,al,am,an,_,_,_⟩;set e:=finCongr ag;refine ⟨e.permCongr x4,e.permCongr y4,e.permCongr z4,a9,ak,?_,?_,?_⟩
 · rw [al];rw [hfx3,hfx2,hfx1,hfx0] at hfx4
   conv_rhs at hfx4 => rw [b,g,l]
   have ah:Multiset.replicate (k0+m2_ones+m2_path) 2+Multiset.replicate t0 2 +
       Multiset.replicate (∑ j:Fin (r - 1),ws j) 2+Multiset.replicate (∑ j:Fin m,u2_p j) 2 =
       Multiset.replicate k 2:=by
     rw [← replicate_add,← replicate_add,← replicate_add,ac]
   have h1:fullCycleType x4+{a} =
       (f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1))+{a}:=by
     rw [hfx4,show a + ∑ i:Fin m,u1_p i=f from ab,← _a,
       ← _a]
     calc (Multiset.replicate (k0+m2_ones+m2_path) 2+Multiset.replicate s 1+{a}) +
             Multiset.replicate t0 2+Multiset.replicate (∑ j:Fin (r - 1),ws j) 2 +
             Multiset.replicate (∑ j:Fin m,u2_p j) 2+{f}
         = (Multiset.replicate (k0+m2_ones+m2_path) 2+Multiset.replicate t0 2 +
             Multiset.replicate (∑ j:Fin (r - 1),ws j) 2 +
             Multiset.replicate (∑ j:Fin m,u2_p j) 2)+Multiset.replicate s 1+{f}+{a}:=by ac_rfl
       _=(Multiset.replicate k 2+Multiset.replicate s 1+{f})+{a}:=by rw [ah]
   exact add_right_cancel h1
 · rw [am,hfy4];rw [hfy2,hfy1,hfy0] at hfy3
   conv_rhs at hfy3 => rw [b,g]
   rw [l]
   have a8:Multiset.replicate t0 2+Multiset.replicate (∑ j:Fin (r - 1),ws j) 2 =
       Multiset.replicate b2 2:=by rw [← replicate_add,a7]
   have ai:Multiset.replicate (∑ j:Fin m,u2_p j) 1 +
       Multiset.replicate (∑ j:Fin m,u1_p j) 1=Multiset.replicate u 1:=by
     rw [← replicate_add,ae]
   have aj:fullCycleType y3=W::ₘ(Multiset.replicate b2 2+Multiset.replicate (∑ j:Fin m,u2_p j) 1):=by
     have h1:fullCycleType y3+{D} =
         (W::ₘ(Multiset.replicate b2 2+Multiset.replicate (∑ j:Fin m,u2_p j) 1))+{D}:=by
       rw [hfy3,show D + ∑ i:Fin m,u2_p i=W from ad,← _a]
       calc {D}+Multiset.replicate t0 2+Multiset.replicate (∑ j:Fin (r - 1),ws j) 2+{W} +
               Multiset.replicate (∑ j:Fin m,u2_p j) 1
           = ((Multiset.replicate t0 2+Multiset.replicate (∑ j:Fin (r - 1),ws j) 2) +
               Multiset.replicate (∑ j:Fin m,u2_p j) 1+{W})+{D}:=by ac_rfl
         _=(Multiset.replicate b2 2+Multiset.replicate (∑ j:Fin m,u2_p j) 1+{W})+{D}:=by
               rw [a8]
     exact add_right_cancel h1
   rw [aj,← _a,← _a]
   calc Multiset.replicate b2 2+Multiset.replicate (∑ j:Fin m,u2_p j) 1+{W} +
           Multiset.replicate (∑ j:Fin m,u1_p j) 1
       = Multiset.replicate b2 2 +
           (Multiset.replicate (∑ j:Fin m,u2_p j) 1+Multiset.replicate (∑ j:Fin m,u1_p j) 1) +
           {W}:=by ac_rfl
     _=Multiset.replicate b2 2+Multiset.replicate u 1+{W}:=by rw [ai]
 · rw [an,hfz4,af]
   congr 1
   funext i
   dsimp only [a4,t,q];rw [if_pos i.isLt,if_pos i.isLt]
   have ar:(0 < i.val∧i.val≤ r - 1)↔(0 < i.val∧i.val < r):=by clear * - ao;omega
   by_cases h1:0 < i.val∧i.val≤ r - 1
   · rw [dif_pos h1,dif_pos (ar.mp h1)]
   · rw [dif_neg h1,dif_neg (mt ar.mpr h1)]
private lemma _ch (L:List ℕ) (k : ∀ x ∈ L,1≤ x)
   (u2 : ℕ) (q:u2≤ (L.map (fun x => (x - 1) / 2)).sum) :
   ∃ pairs:List (ℕ × ℕ),
     pairs.length=L.length ∧
     pairs.map (fun p => p.1+2 * p.2)=L ∧
     (pairs.map Prod.snd).sum=u2 ∧
     (∀ p ∈ pairs,1≤ p.1) ∧
     (u2=(L.map (fun x => (x - 1) / 2)).sum→ ∀ p ∈ pairs,p.1≤ 2):=by
 induction L generalizing u2 with
 | nil =>
   have r:u2=0:=by simpa using q
   exact ⟨[],rfl,rfl,r.symm,(fun _ h => by cases h),(fun _ _ h => by cases h)⟩
 | cons x xs ih =>
   have hx:1≤ x:=k x (mem_cons_self ..);have s : ∀ a ∈ xs,1≤ a:=fun a ha => k a (mem_cons_of_mem x ha);let e:=(x - 1) / 2;let b:=min u2 e
   have f:u2 - b≤ (xs.map (fun a => (a - 1) / 2)).sum:=by
     simp only [map_cons,sum_cons] at q;dsimp only [b,e];omega
   rcases ih s (u2 - b) f with ⟨ps,m,n,o,i,j⟩
   refine ⟨(x - 2 * b,b) :: ps,by simp [m],?_,?_,?_,?_⟩
   · simp only [map_cons,n];congr 1;dsimp only [b,e];omega
   · simp only [map_cons,sum_cons,o];dsimp only [b,e];omega
   · intro p hp;rcases mem_cons.mp hp with rfl | hm
     · dsimp only [b,e];omega
     · exact i p hm
   · intro l p hp;simp only [map_cons,sum_cons] at l
     have d:b=e:=by dsimp only [b,e];omega
     have g:u2 - b=(xs.map (fun a => (a - 1) / 2)).sum:=by
       rw [d];dsimp only [e];omega
     rcases mem_cons.mp hp with rfl | hm
     · rw [d];dsimp only [e];omega
     · exact j g p hm
private lemma _cg (pairs:List (ℕ × ℕ)) (j : ∀ p ∈ pairs,1≤ p.1)
   (u1 : ℕ) (r:u1≤ (pairs.map (fun p => p.1 - 1)).sum) :
   ∃ triples:List (ℕ × ℕ × ℕ),
     triples.length=pairs.length ∧
     triples.map (fun t => (t.1+t.2.2,t.2.1))=pairs ∧
     (triples.map (fun t => t.2.2)).sum=u1 ∧
     (∀ t ∈ triples,1≤ t.1) ∧
     ((∀ p ∈ pairs,p.1≤ 2)→ ∀ t ∈ triples,t.1≤ 2∧(0 < t.2.2→ t.1=1)):=by
 induction pairs generalizing u1 with
 | nil =>
   have s:u1=0:=by simpa using r
   exact ⟨[],rfl,rfl,s.symm,(fun _ h => by cases h),(fun _ _ h => by cases h)⟩
 | cons p ps ih =>
   have hp:1≤ p.1:=j p (mem_cons_self ..);have u : ∀ q ∈ ps,1≤ q.1:=fun q hq => j q (mem_cons_of_mem p hq);let i:=p.1 - 1;let d:=min u1 i
   have e:u1 - d≤ (ps.map (fun q => q.1 - 1)).sum:=by
     simp only [map_cons,sum_cons] at r;dsimp only [d,i];omega
   rcases ih u (u1 - d) e with ⟨ts,m,n,o,f,g⟩
   refine ⟨(p.1 - d,p.2,d) :: ts,by simp [m],?_,?_,?_,?_⟩
   · simp only [map_cons,n];congr 1;rcases p with ⟨a,b⟩;dsimp only [d,i] at hp ⊢;congr 1;omega
   · simp only [map_cons,sum_cons,o];dsimp only [d,i];omega
   · intro t ht;rcases mem_cons.mp ht with rfl | hm
     · dsimp only [d,i];omega
     · exact f t hm
   · intro k t ht;have hp2:p.1≤ 2:=k p (mem_cons_self ..);have l : ∀ q ∈ ps,q.1≤ 2:=fun q hq => k q (mem_cons_of_mem p hq);rcases mem_cons.mp ht with rfl | hm
     · dsimp only [d,i];omega
     · exact g l t hm
private lemma _bg (x : ℕ × ℕ × ℕ) (L:List (ℕ × ℕ × ℕ))
   (hL:L.Pairwise (fun a b => b.1≤ a.1)) :
   ∃ L':List (ℕ × ℕ × ℕ),L'.Perm (x :: L)∧L'.Pairwise (fun a b => b.1≤ a.1):=by
 induction L with
 | nil => exact ⟨[x],List.Perm.refl _,List.pairwise_singleton _ _⟩
 | cons y ys ih =>
   rw [pairwise_cons] at hL
   by_cases f:y.1≤ x.1
   · refine ⟨x :: y :: ys,List.Perm.refl _,pairwise_cons.mpr ⟨?_,pairwise_cons.mpr hL⟩⟩;intro z hz;rcases mem_cons.mp hz with rfl | e
     · exact f
     · exact le_trans (hL.1 z e) f
   · rcases ih hL.2 with ⟨ys',d,g⟩
     refine ⟨y :: ys',(d.cons y).trans (List.Perm.swap x y ys),
       pairwise_cons.mpr ⟨?_,g⟩⟩
     intro z hz;rcases mem_cons.mp (d.mem_iff.mp hz) with rfl | e
     · omega
     · exact hL.1 z e
private lemma _bT (L:List (ℕ × ℕ × ℕ)) (m : ∀ t ∈ L,1≤ t.1) :
   ∃ (S:List (ℕ × ℕ × ℕ)) (r : ℕ),
     S.Perm L ∧
     S.Pairwise (fun a b => b.1≤ a.1) ∧
     r≤ S.length ∧
     (∀ i (hi:i < S.length),i < r→ 2≤ S[i].1) ∧
     (∀ i (hi:i < S.length),r≤ i→ S[i].1=1):=by
 have n : ∃ S:List (ℕ × ℕ × ℕ),S.Perm L∧S.Pairwise (fun a b => b.1≤ a.1):=by
   induction L with
   | nil => exact ⟨[],List.Perm.refl _,List.Pairwise.nil⟩
   | cons x xs ih =>
     rcases ih (fun t ht => m t (mem_cons_of_mem x ht)) with ⟨S0,w,p⟩;rcases _bg x S0 p with ⟨S1,y,q⟩;exact ⟨S1,y.trans (w.cons x),q⟩
 rcases n with ⟨S,e,u⟩;have f : ∀ t ∈ S,1≤ t.1:=fun t ht => m t (e.mem_iff.mp ht)
 have g : ∀ (T:List (ℕ × ℕ × ℕ)),T.Pairwise (fun a b => b.1≤ a.1) →
     (∀ t ∈ T,1≤ t.1) →
     ∃ r : ℕ,r≤ T.length ∧
       (∀ i (hi:i < T.length),i < r→ 2≤ T[i].1) ∧
       (∀ i (hi:i < T.length),r≤ i→ T[i].1=1):=by
   intro T
   induction T with
   | nil => intro _ _;exact ⟨0,le_refl _,fun _ h => absurd h (Nat.not_lt_zero _),
       fun _ h => absurd h (Nat.not_lt_zero _)⟩
   | cons x xs ih =>
     intro j d;rw [pairwise_cons] at j;have hx:1≤ x.1:=d x (mem_cons_self ..);have s : ∀ t ∈ xs,1≤ t.1:=fun t ht => d t (mem_cons_of_mem x ht)
     by_cases v:2≤ x.1
     · rcases ih j.2 s with ⟨r',hr',k,l⟩
       refine ⟨r'+1,by simp;omega,?_,?_⟩
       · intro i hi hlt
         cases i with
         | zero => exact v
         | succ i' => exact k i' (by simp at hi;omega) (by omega)
       · intro i hi hge
         cases i with
         | zero => omega
         | succ i' => exact l i' (by simp at hi;omega) (by omega)
     · refine ⟨0,Nat.zero_le _,fun _ _ h => absurd h (Nat.not_lt_zero _),?_⟩;intro i hi _
       cases i with
       | zero => simp only [getElem_cons_zero];omega
       | succ i' =>
         have o:xs[i']'(by simp at hi;omega) ∈ xs:=List.getElem_mem _
         have hle:=j.1 _ o;have hge:=s _ o;simp only [getElem_cons_succ];omega
 rcases g S u f with ⟨r,hr,k,l⟩;exact ⟨S,r,e,u,hr,k,l⟩
private lemma _b5 {L:List ℕ} {i : ℕ} (hi:i < L.length) :
   L.getD i 0=L[i]:=by
 rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];rfl
private lemma _bQ {L:List ℕ} {i : ℕ} (hi:L.length≤ i) :
   L.getD i 0=0:=by
 rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hi];rfl
private lemma _bk {r : ℕ} (hr1:1≤ r) (ws:Fin (r - 1)→ ℕ) :
   (∑ i:Fin r,((if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0))) =
   2 * ∑ j:Fin (r - 1),ws j:=by
 cases r with
 | zero => omega
 | succ r' =>
   rw [sum_add_distrib]
   have hA:(∑ i:Fin (r'+1),if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) =
       ∑ j:Fin r',ws j:=by
     have h0 : ¬ 0 < (0:Fin (r'+1)).val:=by simp
     rw [Fin.sum_univ_succ,dif_neg h0,zero_add];refine Finset.sum_congr rfl fun j _ => ?_;have hs:0 < j.succ.val:=Nat.succ_pos j.val;rw [dif_pos hs];rfl
   have hB:(∑ i:Fin (r'+1),if h2:i.val < r'+1 - 1 then ws ⟨i.val,h2⟩ else 0) =
       ∑ j:Fin r',ws j:=by
     rw [Fin.sum_univ_castSucc]
     have a : ¬ (Fin.last r').val < r'+1 - 1:=by simp
     rw [dif_neg a,add_zero];refine Finset.sum_congr rfl fun j _ => ?_
     have b:(Fin.castSucc j).val < r'+1 - 1:=by simp only [Fin.val_castSucc];exact j.isLt
     rw [dif_pos b];rfl
   rw [hA,hB];exact (Nat.two_mul (∑ j:Fin r',ws j)).symm
private lemma _aZ {r S R t0 : ℕ} (hr1:1≤ r)
   (a w req:Fin r→ ℕ)
   (o : ∑ i:Fin r,a i=S+(∑ i:Fin r,w i)+2 * t0)
   (g : ∀ i:Fin r,w i+1≤ a i)
   (h:0 < t0→ ∀ i:Fin r,0 < i.val→ a i - w i=req i)
   (e : ∑ i:Fin r,(if 0 < i.val then req i else 0)=R)
   (hRS:R+1≤ S) :
   (0 < t0→ a ⟨0,by omega⟩ - w ⟨0,by omega⟩=(S - R)+2 * t0) ∧
   (∀ i:Fin r,w i+(if i.val=0 then 2 * t0 else 0)+1≤ a i) ∧
   (∑ i:Fin r,(a i - w i - if i.val=0 then 2 * t0 else 0))=S:=by
 have k : ∑ i:Fin r,(a i - w i)=S+2 * t0:=by
   have hadd:(∑ i:Fin r,(a i - w i))+(∑ i:Fin r,w i) = ∑ i:Fin r,a i:=by
     rw [← sum_add_distrib]
     congr 1;funext i;have:=g i;omega
   omega
 cases r with
 | zero => omega
 | succ r' =>
   have b:(a 0 - w 0) + ∑ j:Fin r',(a j.succ - w j.succ)=S+2 * t0:=by
     rw [← Fin.sum_univ_succ (f:=fun i:Fin (r'+1) => a i - w i)];exact k
   have d : ∑ j:Fin r',req j.succ=R:=by
     rw [Fin.sum_univ_succ] at e;simpa using e
   have l:0 < t0→ a 0 - w 0=(S - R)+2 * t0:=by
     intro ht
     have n : ∑ j:Fin r',(a j.succ - w j.succ)=R:=by
       rw [← d];congr 1;funext j;exact h ht j.succ (Nat.succ_pos _)
     omega
   refine ⟨l,?_,?_⟩
   · intro i
     by_cases q:i.val=0
     · have s:i=0:=Fin.ext q;rw [s];simp only [Fin.val_zero,ite_true]
       by_cases p:t0=0
       · rw [p];have:=g 0;omega
       · have h0:=l (by omega);have:=g 0;omega
     · simp only [q,ite_false,add_zero];exact g i
   · rw [Fin.sum_univ_succ]
     have n : ∑ j:Fin r',(a j.succ - w j.succ - if j.succ.val=0 then 2 * t0 else 0) =
         ∑ j:Fin r',(a j.succ - w j.succ):=rfl
     rw [n];simp only [Fin.val_zero,ite_true]
     by_cases p:t0=0
     · rw [p] at b ⊢;omega
     · have h0:=l (by omega)
       have m : ∑ j:Fin r',(a j.succ - w j.succ)=R:=by
         rw [← d];congr 1;funext j;exact h (by omega) j.succ (Nat.succ_pos _)
       rw [m] at b ⊢;omega
private lemma _bX {r b2 : ℕ} (hb2:2 * b2≤ r - 1) :
   let ws:Fin (r - 1)→ ℕ := fun j => if j.val % 2=0∧j.val < 2 * b2 then 1 else 0
   (∑ j:Fin (r - 1),ws j)=b2 ∧
   (∀ i:Fin r,(if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0)=if i.val < 2 * b2 then 1 else 0):=by
 intro ws;refine ⟨?_,?_⟩
 · dsimp only [ws]
   induction b2 with
   | zero => simp
   | succ b ih =>
     have d : ∀ j:Fin (r - 1),
         (if j.val % 2=0∧j.val < 2 * (b+1) then (1 : ℕ) else 0) =
           (if j.val % 2=0∧j.val < 2 * b then 1 else 0) +
             (if j=⟨2 * b,by omega⟩ then 1 else 0):=by
       intro j
       by_cases h1:j.val % 2=0∧j.val < 2 * b
       · have h2:j.val % 2=0∧j.val < 2 * (b+1):=by omega
         have g:j≠ ⟨2 * b,by omega⟩:=fun h => by rw [h] at h1;dsimp at h1;omega
         rw [if_pos h2,if_pos h1,if_neg g]
       · by_cases e:j=⟨2 * b,by omega⟩
         · rw [e]
           have h2:(2 * b) % 2=0∧2 * b < 2 * (b+1):=by omega
           have k : ¬ ((2 * b) % 2=0∧2 * b < 2 * b):=by omega
           rw [if_pos h2,if_neg k,if_pos rfl,zero_add]
         · have h2 : ¬ (j.val % 2=0∧j.val < 2 * (b+1)):=by
             intro h;apply h1;refine ⟨h.1,?_⟩;have g:j.val≠ 2 * b:=fun hv => e (Fin.ext hv);omega
           rw [if_neg h2,if_neg h1,if_neg e]
     simp_rw [d,sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true]
     rw [ih (by omega)]
 · intro i;dsimp only [ws]
   by_cases f:i.val < 2 * b2
   · rw [if_pos f]
     have h2:i.val < r - 1:=by omega
     rw [dif_pos h2]
     by_cases a:i.val % 2=0
     · have ha:i.val % 2=0∧i.val < 2 * b2:=⟨a,f⟩;rw [if_pos ha]
       by_cases h0:0 < i.val
       · rw [dif_pos h0]
         have hb : ¬ ((i.val - 1) % 2=0∧i.val - 1 < 2 * b2):=by omega
         rw [if_neg hb]
       · rw [dif_neg h0]
     · have ha : ¬ (i.val % 2=0∧i.val < 2 * b2):=fun h => a h.1
       have h0:0 < i.val:=by omega
       have hb:(i.val - 1) % 2=0∧i.val - 1 < 2 * b2:=by omega
       rw [dif_pos h0,if_pos hb,if_neg ha]
   · rw [if_neg f]
     have hB:(if h2:i.val < r - 1 then if i.val % 2=0∧i.val < 2 * b2 then 1 else 0 else 0)=0:=by
       by_cases h2:i.val < r - 1
       · rw [dif_pos h2,if_neg (by omega)]
       · rw [dif_neg h2]
     have hA:(if h1:0 < i.val then if (i.val - 1) % 2=0∧i.val - 1 < 2 * b2 then 1 else 0 else 0)=0:=by
       by_cases h1:0 < i.val
       · rw [dif_pos h1,if_neg (by omega)]
       · rw [dif_neg h1]
     rw [hA,hB]
private lemma _bJ (L:List ℕ) (b : ∀ x ∈ L,1≤ x) :
   (L.map (fun x => x - 1)).sum+L.length=L.sum:=by
 induction L with
 | nil => rfl
 | cons x xs ih =>
   have hx:=b x (mem_cons_self ..);have hxs:=ih (fun a ha => b a (mem_cons_of_mem x ha));simp only [map_cons,sum_cons,length_cons];omega
private lemma _aq {m r : ℕ} (hrm:r≤ m)
   (a:Fin m→ ℕ) (b : ∀ i:Fin m,r≤ i.val→ a i=1) :
   (∑ i:Fin r,a ⟨i.val,by omega⟩)+(m - r) = ∑ i:Fin m,a i:=by
 have h1:(ofFn a).sum=(ofFn (fun i:Fin r => a ⟨i.val,by omega⟩)).sum+(m - r):=by
   have d:ofFn a=ofFn (fun i:Fin r => a ⟨i.val,by omega⟩) ++ List.replicate (m - r) 1:=by
     apply ext_getElem (by simp;omega)
     intro i e hi2;rw [getElem_ofFn]
     by_cases hir:i < r
     · rw [List.getElem_append_left (by simp;omega),getElem_ofFn]
     · rw [List.getElem_append_right (by simp;omega),getElem_replicate]
       exact b ⟨i,by simp at e;omega⟩ (by dsimp only;omega)
   rw [d,List.sum_append,List.sum_replicate,smul_eq_mul,mul_one]
 rw [_w,_w] at h1;exact h1.symm
private lemma _au {d : ℕ} {c:Multiset ℕ}
   (a2 : ∀ x ∈ c,1≤ x) (ae:c.sum=d)
   (u2 u1 : ℕ)
   (ah : ∀ L:List ℕ,(L:Multiset ℕ)=c →
     u2≤ (L.map (fun x => (x - 1) / 2)).sum)
   (aa:u1+2 * u2+c.card < d) :
   ∃ (S:List (ℕ × ℕ × ℕ)) (r : ℕ),
     S.length=c.card ∧
     1≤ r∧r≤ S.length ∧
     S.Pairwise (fun a b => b.1≤ a.1) ∧
     ((S.map (fun t => t.1+2 * t.2.1+t.2.2):List ℕ):Multiset ℕ)=c ∧
     (S.map (fun t => t.2.1)).sum=u2 ∧
     (S.map (fun t => t.2.2)).sum=u1 ∧
     (S.map Prod.fst).sum+2 * u2+u1=d ∧
     (∀ i (hi:i < S.length),i < r→ 2≤ S[i].1) ∧
     (∀ i (hi:i < S.length),r≤ i→ S[i].1=1) ∧
     ((∀ L:List ℕ,(L:Multiset ℕ)=c→ u2=(L.map (fun x => (x - 1) / 2)).sum) →
       ∀ t ∈ S,t.1≤ 2∧(0 < t.2.2→ t.1=1)):=by
 rcases Quotient.exists_rep c with ⟨L0,e⟩
 have h:L0.length=c.card:=by rw [← e];exact (Multiset.coe_card L0).symm
 have s:L0.sum=d:=by rw [← ae,← e];exact (Multiset.sum_coe L0).symm
 have u : ∀ x ∈ L0,1≤ x:=fun x hx => a2 x (e ▸ Multiset.mem_coe.mpr hx)
 rcases _ch L0 u u2 (ah L0 e) with
   ⟨ps,k,l,q,m,v⟩
 have ab:(ps.map Prod.fst).sum+2 * u2=d:=by
   have h1:(ps.map (fun p => p.1+2 * p.2)).sum=(ps.map Prod.fst).sum+2 * (ps.map Prod.snd).sum:=by
     clear * -;induction ps with
     | nil => simp
     | cons p ps ih => simp only [map_cons,sum_cons] at ih ⊢;omega
   rw [l,s,q] at h1;exact h1.symm
 have o:u1≤ (ps.map (fun p => p.1 - 1)).sum:=by
   have h1:=_bJ (ps.map Prod.fst) (by
     intro x hx;rw [List.mem_map] at hx;rcases hx with ⟨p,hp,rfl⟩;exact m p hp)
   rw [List.map_map,List.length_map,k,h] at h1;change (ps.map (fun p => p.1 - 1)).sum+c.card=(ps.map Prod.fst).sum at h1;omega
 rcases _cg ps m u1 o with
   ⟨ts,w,n,a6,y,z⟩
 have a3:(ts.map (fun t => t.2.1)).sum=u2:=by
   rw [← q,← n,List.map_map];rfl
 have f:ts.map (fun t => t.1+2 * t.2.1+t.2.2)=L0:=by
   rw [← l,← n,List.map_map]
   congr 1;funext t;dsimp;omega
 rcases _bT ts y with ⟨S,r,g,aj,a8,ad,a9⟩
 have a4:S.length=c.card:=by rw [g.length_eq,w,k,h]
 have a0:(S.map (fun t => t.2.1)).sum=u2:=by
   rw [(g.map _).sum_eq,a3]
 have a1:(S.map (fun t => t.2.2)).sum=u1:=by
   rw [(g.map _).sum_eq,a6]
 have j:((S.map (fun t => t.1+2 * t.2.1+t.2.2):List ℕ):Multiset ℕ)=c:=by
   rw [← e,← f];exact Quotient.sound (g.map _)
 have a5:(S.map Prod.fst).sum+2 * u2+u1=d:=by
   have h1:(S.map (fun t => t.1+2 * t.2.1+t.2.2)).sum =
       (S.map Prod.fst).sum+2 * (S.map (fun t => t.2.1)).sum+(S.map (fun t => t.2.2)).sum:=by
     clear * -;induction S with
     | nil => simp
     | cons t ts ih => simp only [map_cons,sum_cons] at ih ⊢;omega
   have h2:(S.map (fun t => t.1+2 * t.2.1+t.2.2)).sum=d:=by
     rw [← Multiset.sum_coe,j,ae]
   rw [h2,a0,a1] at h1;exact h1.symm
 have ai:1≤ r:=by
   by_contra h0
   have hr0:r=0:=by omega
   have af:(S.map Prod.fst).sum=S.length:=by
     have a7:S.map Prod.fst=List.replicate S.length 1:=by
       apply ext_getElem (by simp)
       intro i ag hi2;rw [List.getElem_map,getElem_replicate]
       exact a9 i (by simp at ag;exact ag) (by omega)
     rw [a7,List.sum_replicate,smul_eq_mul,mul_one]
   omega
 refine ⟨S,r,a4,ai,a8,aj,j,a0,a1,a5,ad,a9,?_⟩;intro ac t ht;exact z (v (ac L0 e)) t (g.mem_iff.mp ht)
private lemma _bY {h s f0 k0 : ℕ} (hh:1≤ h)
   (hfk:f0+k0=2 * h+1) :
   (if f0=1 then 3 else if f0 % 2=1 then 2 else 3)+1≤ f0+2 * k0+s:=by
 by_cases h1:f0=1
 · rw [if_pos h1];omega
 · rw [if_neg h1]
   by_cases h2:f0 % 2=1
   · rw [if_pos h2];omega
   · rw [if_neg h2];omega
private lemma _bf {r b2 : ℕ} (n:1≤ r) (caps:List ℕ)
   (k:caps.length=r) (d:caps.Pairwise (· ≥ ·)) :
   ∃ (ws:Fin (r - 1)→ ℕ) (t0 : ℕ),
     (∑ j:Fin (r - 1),ws j)+t0=b2 ∧
     (∑ i:Fin r,((if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
       (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0)))=2 * ∑ j:Fin (r - 1),ws j ∧
     (∀ i:Fin r,(if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
       (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0)≤ caps[i.val]'(by omega)) ∧
     (0 < t0→ ∀ i:Fin r,∀ hi0:0 < i.val,
       ws ⟨i.val - 1,by omega⟩+(if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0) =
         caps[i.val]'(by omega)):=by
 rcases _ar caps d b2 with
   ⟨a,t0,m,f,g,h⟩
 have l:a.length=r - 1:=by omega
 let ws:Fin (r - 1)→ ℕ := fun j => a[j.val]'(by omega)
 have b : ∑ j:Fin (r - 1),ws j=a.sum:=by
   rw [← _w];congr 1
   apply ext_getElem (by simp;omega);intro i hi1 hi2;simp [ws]
 have e : ∀ i:Fin r,
     (if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
       (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0) =
     (if h1:0 < i.val then a.getD (i.val - 1) 0 else 0)+a.getD i.val 0:=by
   intro i;dsimp only [ws];congr 1
   · by_cases h1:0 < i.val
     · rw [dif_pos h1,dif_pos h1,_b5 (by omega)]
     · rw [dif_neg h1,dif_neg h1]
   · by_cases h2:i.val < r - 1
     · rw [dif_pos h2,_b5 (by omega)]
     · rw [dif_neg h2,_bQ (by omega)]
 refine ⟨ws,t0,by rw [b];exact f,_bk n ws,
   fun i => by rw [e i];exact g i.val (by omega),fun ht i hi0 => ?_⟩
 have h1:=h ht i.val (by omega) hi0
 have h2:=e i;rw [dif_pos hi0,dif_pos hi0] at h2;rw [h2];exact h1
private lemma _b9 {m r t0 : ℕ} (hrm:r≤ m) (hr1:1≤ r)
   (S:List (ℕ × ℕ × ℕ)) (h:S.length=m) {c:Multiset ℕ}
   (e:((S.map (fun t => t.1+2 * t.2.1+t.2.2):List ℕ):Multiset ℕ)=c)
   (j : ∀ i (hi:i < S.length),r≤ i→ S[i].1=1)
   (ws:Fin (r - 1)→ ℕ)
   (w_in:Fin r→ ℕ)
   (b : ∀ i:Fin r,w_in i =
     (if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0))
   (d : ∀ i:Fin r,w_in i+(if i.val=0 then 2 * t0 else 0)+1≤ (S[i.val]'(by omega)).1) :
   let a:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).1
   let u2_p:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.1
   let u1_p:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.2
   let c0:Fin m→ ℕ := fun i =>
     if hi:i.val < r then a i - w_in ⟨i.val,hi⟩ - (if i.val=0 then 2 * t0 else 0) else 1
   c=Finset.univ.val.map (fun i:Fin m =>
     c0 i+(if i.val=0 then 2 * t0 else 0) +
     (if h1:0 < i.val∧i.val < r then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < r - 1 then ws ⟨i.val,by omega⟩ else 0) +
     2 * u2_p i+u1_p i):=by
 intro a u2_p u1_p c0
 conv_lhs => rw [← e]
 rw [_U]
 congr 1
 apply ext_getElem (by simp;omega)
 intro i l hi2;rw [List.getElem_map,getElem_ofFn];dsimp only [c0,a,u2_p,u1_p]
 by_cases g:i < r
 · rw [dif_pos g];have n:=d ⟨i,g⟩;have k:=b ⟨i,g⟩;dsimp only at n k
   have f:(0 < i∧i < r)↔0 < i:=by omega
   by_cases h0:0 < i
   · rw [dif_pos (f.mpr h0)];rw [dif_pos h0] at k;omega
   · rw [dif_neg (mt f.mp h0)];rw [dif_neg h0] at k;omega
 · rw [dif_neg g]
   have o:i < S.length:=by simp at l;exact l
   have p:=j i o (by omega)
   have q : ¬ i=0:=by omega
   have s : ¬ (0 < i∧i < r):=by omega
   have u : ¬ i < r - 1:=by omega
   rw [if_neg q,dif_neg s,dif_neg u,p]
private lemma _aU {d h f k s W b2 u f0 k0 u2 u1 : ℕ} {c:Multiset ℕ}
   (hh:1≤ h) (aa : ∀ x ∈ c,1≤ x)
   (au:f+2 * k+s=d) (av:W+2 * b2+u=d) (aw:c.sum=d)
   (l:b2≤ k) (p:k+s+b2+u+c.card+2 * h=d)
   (ax:1≤ f0) (a2:f0+k0=2 * h+1)
   (n:k0+u2=k - b2) (b:u2+u1=u)
   (w : ∀ L:List ℕ,(L:Multiset ℕ)=c →
     u2≤ (L.map (fun x => (x - 1) / 2)).sum) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z=c:=by
 let m:=c.card
 rcases _au aa aw u2 u1 w (by omega) with
   ⟨S,r,a5,a9,as,b0,a7,aj,ak,ae,al,am,_⟩
 have a8:r≤ m:=by dsimp only [m];omega
 let a:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).1
 let ab:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.1
 let ac:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.2
 have a0 : ∑ i:Fin m,a i=(S.map Prod.fst).sum:=by
   rw [← _w];congr 1
   apply ext_getElem (by simp;omega);intro i aq ar;simp [a]
 have e : ∑ i:Fin m,ab i=u2:=by
   rw [← aj,← _w];congr 1
   apply ext_getElem (by simp;omega);intro i aq ar;simp [ab]
 have q : ∑ i:Fin m,ac i=u1:=by
   rw [← ak,← _w];congr 1
   apply ext_getElem (by simp;omega);intro i aq ar;simp [ac]
 let t:List ℕ := ofFn (fun i:Fin r => a ⟨i.val,by omega⟩ - 1)
 have a1:t.Pairwise (· ≥ ·):=by
   rw [List.pairwise_iff_getElem];intro i j hi hj az;simp only [t,List.length_ofFn] at hi hj;simp only [t,getElem_ofFn,a]
   have an:=(List.pairwise_iff_getElem.mp b0) i j (by omega) (by omega) az
   omega
 rcases _bf (b2:=b2) a9 t (by simp [t]) a1 with
   ⟨ws,t0,g,a6,af,ag⟩
 let o:Fin r→ ℕ := fun i =>
   (if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
   (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0)
 have ah : ∀ i:Fin r,o i+1≤ a ⟨i.val,by omega⟩:=fun i => by
   have h1:=af i
   have ao:t[i.val]'(by simp [t])=a ⟨i.val,by omega⟩ - 1:=by
     dsimp only [t];rw [getElem_ofFn]
   rw [ao] at h1
   have h2:2≤ a ⟨i.val,by omega⟩:=al i.val (by omega) i.isLt
   change o i≤ a ⟨i.val,by omega⟩ - 1 at h1;omega
 have a3 : ∑ i:Fin r,a ⟨i.val,by omega⟩ =
     ((f0+2 * k0+s)+(r - 1))+(∑ i:Fin r,o i)+2 * t0:=by
   have ap:=_aq a8 a (fun i hi => am i.val (by omega) hi)
   rw [a0] at ap;change (∑ i:Fin r,o i)=2 * ∑ j:Fin (r - 1),ws j at a6;rw [a6];clear * - ap ae g p a2 n b l a8 a9 a5;dsimp only [m] at ap a8;omega
 have ad:0 < t0→ ∀ i:Fin r,0 < i.val→ a ⟨i.val,by omega⟩ - o i=1:=fun ht i hi0 => by
   have h1:=ag ht i hi0;simp only [t,getElem_ofFn] at h1
   have h2:2≤ a ⟨i.val,by omega⟩:=al i.val (by omega) i.isLt
   have ay:o i=ws ⟨i.val - 1,by omega⟩+(if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0):=by
     dsimp only [o];rw [dif_pos hi0]
   rw [ay,h1];omega
 have a4 : ∑ i:Fin r,(if 0 < i.val then (1 : ℕ) else 0)=r - 1:=by
   cases r with
   | zero => omega
   | succ r' => rw [Fin.sum_univ_succ];simp
 rcases _aZ a9 (fun i => a ⟨i.val,by omega⟩) o (fun _ => 1)
     a3 ah ad a4 (by omega) with
   ⟨hc0_t0,hw_t0_le,hc0_sum_eq⟩
 let c0:Fin m→ ℕ := fun i =>
   if hi:i.val < r then a i - o ⟨i.val,hi⟩ - (if i.val=0 then 2 * t0 else 0) else 1
 have v:=_bY (s:=s) hh a2
 refine _b2 (f0:=f0) (k0:=k0) (m2_ones:=0) (m1_ones:=m - r)
   (m1_path:=r - 1) (m2_path:=0) (t0:=t0)
   hh ax a2 a9 a8 (by omega) (by omega) (fun h => absurd h (Nat.lt_irrefl 0))
   c0 ab ac ws ?_ ?_ (fun _ h => absurd h (Nat.lt_irrefl 0)) ?_ ?_
   (fun i _ => by omega)
   (by rw [q];clear * - au p a2 n b l a8 a9;dsimp only [m];omega)
   (by rw [e];clear * - g n l;omega)
   (by rw [e];clear * - av p a2 n b l a8 a9;dsimp only [m];omega)
   (by clear * - g;omega)
   (by rw [e,q];exact b)
   (by rw [e,q];clear * - g p a2 n b l a8 a9;dsimp only [m];omega)
   (_b9 a8 a9 S a5 a7 am ws o (fun _ => rfl) hw_t0_le)
 · intro i;dsimp only [c0]
   by_cases hi:i.val < r
   · rw [dif_pos hi];have h1:=hw_t0_le ⟨i.val,hi⟩;dsimp only at h1
     have ai:(⟨i.val,by omega⟩:Fin m)=i:=Fin.ext rfl
     rw [ai] at h1;omega
   · rw [dif_neg hi]
 · intro i hi;dsimp only [c0];rw [dif_neg (by omega)]
 · simp only [add_zero,mul_zero];rw [← hc0_sum_eq]
   congr 1;funext i;dsimp only [c0];rw [dif_pos i.isLt]
 · intro ht;dsimp only [c0]
   have h0:((⟨0,by omega⟩:Fin m).val) < r:=by dsimp;omega
   rw [dif_pos h0]
   have h1:a ⟨0,by omega⟩ - o ⟨0,h0⟩ =
       ((f0+2 * k0+s)+(r - 1) - (r - 1))+2 * t0:=hc0_t0 ht
   simp only [ite_true];clear * - h1 v;omega
private lemma _bm {r m1_path m2_path : ℕ}
   (hr1:1≤ r) (e:m1_path+m2_path=r - 1) (a:0 < m2_path→ 2≤ m1_path) :
   (∑ i:Fin r,if 0 < i.val then
     (if m2_path=0 then 1 else if i.val < m1_path then 1 else 2) else 0) =
   (if m2_path=0 then r - 1 else m1_path+2 * m2_path+1):=by
 by_cases d:m2_path=0
 · simp only [d,ite_true]
   cases r with
   | zero => omega
   | succ r' => rw [Fin.sum_univ_succ];simp
 · simp only [d,ite_false]
   have f:2≤ m1_path:=a (by omega)
   have b:ofFn (fun i:Fin r => if 0 < i.val then (if i.val < m1_path then 1 else 2) else 0) =
       [0] ++ List.replicate (m1_path - 1) 1 ++ List.replicate (m2_path+1) 2:=by
     apply ext_getElem (by simp;omega)
     intro i hi1 hi2;rw [getElem_ofFn]
     by_cases h0:i=0
     · subst h0;simp
     · by_cases h1:i < m1_path
       · rw [List.getElem_append_left (by simp;omega),
           List.getElem_append_right (by simp;omega),getElem_replicate]
         simp only [show 0 < i by omega,h1,ite_true]
       · rw [List.getElem_append_right (by simp;omega),getElem_replicate]
         simp only [show 0 < i by omega,h1,ite_true,ite_false]
   rw [← _w,b];simp only [List.sum_append,List.sum_singleton,List.sum_replicate,smul_eq_mul];omega
private lemma _bK {m r b2 m1_path m2_path : ℕ}
   (v:1≤ r) (hrm:r≤ m)
   (S:List (ℕ × ℕ × ℕ)) (q:S.length=m)
   (w:S.Pairwise (fun a b => b.1≤ a.1))
   (n : ∀ i (hi:i < S.length),i < r→ 2≤ S[i].1) :
   let a:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).1
   let req:Fin r→ ℕ := fun i => if m2_path=0 then 1 else if i.val < m1_path then 1 else 2
   ∃ (ws:Fin (r - 1)→ ℕ) (t0 : ℕ),
     let w_in:Fin r→ ℕ := fun i =>
       (if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
       (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0)
     (∑ j:Fin (r - 1),ws j)+t0=b2 ∧
     (∑ i:Fin r,w_in i)=2 * ∑ j:Fin (r - 1),ws j ∧
     (∀ i:Fin r,w_in i+1≤ a ⟨i.val,by omega⟩) ∧
     (∀ i:Fin r,0 < m2_path→ m1_path≤ i.val→ w_in i+2≤ a ⟨i.val,by omega⟩) ∧
     (0 < t0→ ∀ i:Fin r,0 < i.val→ a ⟨i.val,by omega⟩ - w_in i=req i):=by
 intro a req
 let d:List ℕ := ofFn (fun i:Fin r =>
   if m2_path=0 then a ⟨i.val,by omega⟩ - 1
   else if i.val < m1_path then a ⟨i.val,by omega⟩ - 1
   else a ⟨i.val,by omega⟩ - 2)
 have f:d.Pairwise (· ≥ ·):=by
   rw [List.pairwise_iff_getElem];intro i j hi hj x;simp only [d,List.length_ofFn] at hi hj;simp only [d,getElem_ofFn,a]
   have s:=(List.pairwise_iff_getElem.mp w) i j (by omega) (by omega) x
   by_cases e:m2_path=0
   · simp only [e,ite_true];omega
   · simp only [e,ite_false]
     by_cases g:i < m1_path <;> by_cases t:j < m1_path
     · simp only [g,t,ite_true];omega
     · simp only [g,t,ite_true,ite_false];omega
     · omega
     · simp only [g,t,ite_false];omega
 rcases _bf (b2:=b2) v d (by simp [d]) f with
   ⟨ws,t0,l,o,k,p⟩
 refine ⟨ws,t0,l,o,?_,?_,?_⟩
 · intro i;dsimp only;have h1:=k i
   have h:d[i.val]'(by simp [d]) =
       (if m2_path=0 then a ⟨i.val,by omega⟩ - 1
        else if i.val < m1_path then a ⟨i.val,by omega⟩ - 1
        else a ⟨i.val,by omega⟩ - 2):=by
     dsimp only [d];rw [getElem_ofFn]
   rw [h] at h1
   have h2:2≤ a ⟨i.val,by omega⟩:=n i.val (by omega) i.isLt
   by_cases e:m2_path=0
   · rw [if_pos e] at h1;omega
   · rw [if_neg e] at h1
     by_cases g:i.val < m1_path
     · rw [if_pos g] at h1;omega
     · rw [if_neg g] at h1;omega
 · intro i hm2p g;dsimp only;have h1:=k i
   have h:d[i.val]'(by simp [d]) =
       (if m2_path=0 then a ⟨i.val,by omega⟩ - 1
        else if i.val < m1_path then a ⟨i.val,by omega⟩ - 1
        else a ⟨i.val,by omega⟩ - 2):=by
     dsimp only [d];rw [getElem_ofFn]
   rw [h] at h1
   have h2:2≤ a ⟨i.val,by omega⟩:=n i.val (by omega) i.isLt
   rw [if_neg (by omega),if_neg (by omega)] at h1;omega
 · intro ht i u;dsimp only;have h1:=p ht i u
   have h:d[i.val]'(by simp [d]) =
       (if m2_path=0 then a ⟨i.val,by omega⟩ - 1
        else if i.val < m1_path then a ⟨i.val,by omega⟩ - 1
        else a ⟨i.val,by omega⟩ - 2):=by
     dsimp only [d];rw [getElem_ofFn]
   rw [h] at h1
   have h2:2≤ a ⟨i.val,by omega⟩:=n i.val (by omega) i.isLt
   dsimp only [req];rw [dif_pos u,h1]
   by_cases e:m2_path=0
   · rw [if_pos e,if_pos e];omega
   · rw [if_neg e,if_neg e]
     by_cases g:i.val < m1_path
     · rw [if_pos g,if_pos g];omega
     · rw [if_neg g,if_neg g];omega
private lemma _aw {d h f k s W b2 u m r m2_ones m2_path m1_ones m1_path : ℕ}
   {c:Multiset ℕ} (S:List (ℕ × ℕ × ℕ))
   (hh:1≤ h) (au:f+2 * k+s=d) (av:W+2 * b2+u=d)
   (n:b2≤ k) (v:k+s+b2+u+m+2 * h=d)
   (a6:S.length=m) (aa:1≤ r) (ad:r≤ m)
   (g:m2_ones+m1_ones=m - r) (e:m1_path+m2_path=r - 1)
   (o:m2_ones+m2_path=k - b2 - 2 * h - u)
   (w:0 < m2_path→ 2≤ m1_path)
   (p:2 * h+u < k - b2)
   (aw:S.Pairwise (fun a b => b.1≤ a.1))
   (ab:((S.map (fun t => t.1+2 * t.2.1+t.2.2):List ℕ):Multiset ℕ)=c)
   (ah:(S.map (fun t => t.2.1)).sum=u) (ai:(S.map (fun t => t.2.2)).sum=0)
   (ae:(S.map Prod.fst).sum+2 * u+0=d)
   (an : ∀ i (hi:i < S.length),i < r→ 2≤ S[i].1)
   (aj : ∀ i (hi:i < S.length),r≤ i→ S[i].1=1) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z=c:=by
 let a:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).1
 let af:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.1
 let a5:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.2
 have a1 : ∑ i:Fin m,a i=(S.map Prod.fst).sum:=by
   rw [← _w];congr 1
   apply ext_getElem (by simp;omega);intro i al as;simp [a]
 have l : ∑ i:Fin m,af i=u:=by
   rw [← ah,← _w];congr 1
   apply ext_getElem (by simp;omega);intro i al as;simp [af]
 have a0 : ∑ i:Fin m,a5 i=0:=by
   rw [← ai,← _w];congr 1
   apply ext_getElem (by simp;omega);intro i al as;simp [a5]
 have a7 : ∀ i:Fin m,a5 i=0:=fun i => by
   have hle:a5 i≤ ∑ j:Fin m,a5 j :=
     Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
   omega
 rcases _bK (b2:=b2) (m1_path:=m1_path) (m2_path:=m2_path)
     aa ad S a6 aw an with
   ⟨ws,t0,hws_sum,hw_sum,hw_le,hw_le_x2,ht0_eq⟩
 let a2:Fin r→ ℕ := fun i =>
   (if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
   (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0)
 let q:=(1+2 * (2 * h)+s)+m2_ones+m1_path+2 * m2_path
 have a8 : ∑ i:Fin r,a ⟨i.val,by omega⟩=q+(∑ i:Fin r,a2 i)+2 * t0:=by
   have aq:=_aq ad a (fun i hi => aj i.val (by omega) hi)
   rw [a1] at aq;have ao:(∑ i:Fin r,a2 i)=2 * ∑ j:Fin (r - 1),ws j:=hw_sum;rw [ao];dsimp only [q];clear * - aq ae hws_sum v g e o p n ad aa;omega
 let ar:Fin r→ ℕ := fun i =>
   if m2_path=0 then 1 else if i.val < m1_path then 1 else 2
 let a3:=if m2_path=0 then r - 1 else m1_path+2 * m2_path+1
 have a9 : ∑ i:Fin r,(if 0 < i.val then ar i else 0)=a3 :=
   _bm aa e w
 have a4:4≤ q - a3:=by
   dsimp only [q,a3]
   by_cases ag:m2_path=0
   · rw [if_pos ag];clear * - hh e ag;omega
   · rw [if_neg ag];clear * - hh;omega
 rcases _aZ aa (fun i => a ⟨i.val,by omega⟩) a2 ar
     a8 hw_le ht0_eq a9 (by clear * - a4;omega) with
   ⟨hc0_t0,hw_t0_le,hc0_sum_eq⟩
 let c0:Fin m→ ℕ := fun i =>
   if hi:i.val < r then a i - a2 ⟨i.val,hi⟩ - (if i.val=0 then 2 * t0 else 0) else 1
 refine _b2 (f0:=1) (k0:=2 * h) (m2_ones:=m2_ones) (m1_ones:=m1_ones)
   (m1_path:=m1_path) (m2_path:=m2_path) (t0:=t0)
   hh (le_refl 1) (by omega) aa ad g e (fun hp => by have:=w hp;omega)
   c0 af a5 ws ?_ ?_ ?_ ?_ ?_
   (fun i hi => absurd (a7 i) (by omega))
   (by rw [a0];clear * - au v g e o p n ad aa;omega)
   (by rw [l];clear * - hws_sum o p n;omega)
   (by rw [l];clear * - av v g e o p n ad aa;omega)
   (by clear * - hws_sum;omega)
   (by rw [l,a0];omega)
   (by rw [l,a0];clear * - hws_sum v g e o p n ad aa;omega)
   (_b9 ad aa S a6 ab aj ws a2 (fun _ => rfl) hw_t0_le)
 · intro i;dsimp only [c0]
   by_cases hi:i.val < r
   · rw [dif_pos hi];have h1:=hw_t0_le ⟨i.val,hi⟩;dsimp only at h1
     have ak:(⟨i.val,by omega⟩:Fin m)=i:=Fin.ext rfl
     rw [ak] at h1;omega
   · rw [dif_neg hi]
 · intro i hi;dsimp only [c0];rw [dif_neg (by omega)]
 · intro i am al ap;dsimp only [c0];rw [dif_pos ap];have ac:=w am
   rw [if_neg (show ¬ i.val=0 by clear * - ac al;omega)]
   have h2:a2 ⟨i.val,ap⟩+2≤ a i:=by
     have h:=hw_le_x2 ⟨i.val,ap⟩ am al;dsimp only at h;exact h
   omega
 · dsimp only [q] at hc0_sum_eq;rw [← hc0_sum_eq];congr 1;funext i;dsimp only [c0];rw [dif_pos i.isLt]
 · intro ht;dsimp only [c0]
   have h0:((⟨0,by omega⟩:Fin m).val) < r:=by dsimp;omega
   rw [dif_pos h0]
   have h1:a ⟨0,by omega⟩ - a2 ⟨0,h0⟩=(q - a3)+2 * t0:=hc0_t0 ht
   simp only [ite_true];clear * - h1 a4;omega
private lemma _bC {d h f k s W b2 u : ℕ} {c:Multiset ℕ}
   (hh:1≤ h) (hf:3≤ f) (q : ∀ x ∈ c,1≤ x)
   (w:f+2 * k+s=d) (a0:W+2 * b2+u=d) (a5:c.sum=d)
   (e:b2≤ k) (g:k+s+b2+u+c.card+2 * h=d)
   (i:2 * h+u < k - b2)
   (b : ∀ L:List ℕ,(L:Multiset ℕ)=c →
     u≤ (L.map (fun x => (x - 1) / 2)).sum) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z=c:=by
 let m:=c.card;let m2:=k - b2 - 2 * h - u
 rcases _au q a5 u 0 b (by omega) with
   ⟨S,r,l,a2,a3,a4,a,o,p,n,t,v,_⟩
 have a1:r≤ m:=by dsimp only [m];omega
 by_cases j:m2≤ m - r
 · exact _aw S hh w a0 e g l a2 a1
     (m2_ones:=m2) (m2_path:=0) (m1_ones:=(m - r) - m2) (m1_path:=r - 1)
     (by omega) (by omega) (by dsimp only [m2];omega)
     (fun h => absurd h (Nat.lt_irrefl 0)) i a4 a o p n t v
 · exact _aw S hh w a0 e g l a2 a1
     (m2_ones:=m - r) (m2_path:=m2 - (m - r)) (m1_ones:=0) (m1_path:=(r - 1) - (m2 - (m - r)))
     (by omega) (by dsimp only [m2,m] at j ⊢;omega) (by dsimp only [m2];omega)
     (fun _ => by dsimp only [m2,m] at j ⊢;omega) i a4 a o p n t v
private lemma _bL {m r b2 : ℕ} (hr1:1≤ r) (hb2:2 * b2≤ r - 1)
   (S:List (ℕ × ℕ × ℕ)) (j:S.length=m) {c:Multiset ℕ}
   (b:((S.map (fun t => t.1+2 * t.2.1+t.2.2):List ℕ):Multiset ℕ)=c)
   (f : ∀ i:Fin m,i.val < r→ (S[i.val]'(by omega)).1=2)
   (k : ∀ i (hi:i < S.length),r≤ i→ S[i].1=1)
   (ws:Fin (r - 1)→ ℕ)
   (g : ∀ i:Fin r,(if h1:0 < i.val then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < r - 1 then ws ⟨i.val,h2⟩ else 0)=if i.val < 2 * b2 then 1 else 0) :
   let u2_p:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.1
   let u1_p:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.2
   let c0:Fin m→ ℕ := fun i => if i.val < 2 * b2 then 1 else if i.val < r then 2 else 1
   c=Finset.univ.val.map (fun i:Fin m =>
     c0 i+(if i.val=0 then 2 * 0 else 0) +
     (if h1:0 < i.val∧i.val < r then ws ⟨i.val - 1,by omega⟩ else 0) +
     (if h2:i.val < r - 1 then ws ⟨i.val,by omega⟩ else 0) +
     2 * u2_p i+u1_p i):=by
 intro u2_p u1_p c0
 conv_lhs => rw [← b]
 rw [_U]
 congr 1
 apply ext_getElem (by simp;omega)
 intro i n hi2;rw [List.getElem_map,getElem_ofFn];dsimp only [c0,u2_p,u1_p]
 have l:(if i=0 then 2 * 0 else 0)=0:=by split_ifs <;> rfl
 rw [l,add_zero]
 have o:i < S.length:=by simp at n;exact n
 by_cases h:i < r
 · have p:(S[i]'(by omega)).1=2:=f ⟨i,by omega⟩ h
   have a:=g ⟨i,h⟩;dsimp only at a
   have d:(0 < i∧i < r)↔0 < i:=by omega
   have e:(if h1:0 < i∧i < r then ws ⟨i - 1,by omega⟩ else 0) +
       (if h2:i < r - 1 then ws ⟨i,h2⟩ else 0)=if i < 2 * b2 then 1 else 0:=by
     by_cases h0:0 < i
     · rw [dif_pos (d.mpr h0)];rw [dif_pos h0] at a;exact a
     · rw [dif_neg (mt d.mp h0)];rw [dif_neg h0] at a;exact a
   rw [p]
   by_cases hb:i < 2 * b2
   · rw [if_pos hb] at e ⊢;omega
   · rw [if_neg hb,if_pos h];rw [if_neg hb] at e;omega
 · have q:(S[i]'(by omega)).1=1:=k i o (by omega)
   rw [if_neg (by omega),if_neg h,dif_neg (by omega),dif_neg (by omega),q]
private lemma _bD {d h f k s W b2 u : ℕ} {c:Multiset ℕ}
   (hh:1≤ h) (a2 : ∀ x ∈ c,1≤ x)
   (hdA:f+2 * k+s=d) (hdB:W+2 * b2+u=d) (aj:c.sum=d)
   (ae:b2≤ k) (af:k+s+b2+u+c.card+2 * h=d)
   (max_u2 : ℕ)
   (p : ∀ L:List ℕ,(L:Multiset ℕ)=c →
     max_u2=(L.map (fun x => (x - 1) / 2)).sum)
   (a9:max_u2+2 * h < k - b2)
   (aa:max_u2 < u) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z=c:=by
 let m:=c.card;let e:=k - b2;let m2:=e - 2 * h - max_u2;let u1:=u - max_u2
 rcases _au a2 aj max_u2 u1
     (fun L hL => le_of_eq (p L hL))
     (by dsimp only [u1,e,m];omega) with
   ⟨S,r,hS_len,hr1,hr_le,_,hS_full,hS_u2,hS_u1,hS_sum,hge2,heq1,hle2_all⟩
 have w : ∀ t ∈ S,t.1≤ 2∧(0 < t.2.2→ t.1=1):=hle2_all p
 have ah:r≤ m:=by dsimp only [m];omega
 let a:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).1
 let a3:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.1
 let a4:Fin m→ ℕ := fun i => (S[i.val]'(by omega)).2.2
 have q : ∀ i:Fin m,i.val < r→ a i=2:=fun i hi => by
   have h1:=hge2 i.val (by omega) hi
   have h2:=(w (S[i.val]'(by omega)) (List.getElem_mem (l:=S) (n:=i.val) (by omega))).1
   dsimp only [a];omega
 have v : ∑ i:Fin m,a i=(S.map Prod.fst).sum:=by
   rw [← _w];congr 1
   apply ext_getElem (by simp;omega);intro i ab ag;simp [a]
 have b : ∑ i:Fin m,a3 i=max_u2:=by
   rw [← hS_u2,← _w];congr 1
   apply ext_getElem (by simp;omega);intro i ab ag;simp [a3]
 have g : ∑ i:Fin m,a4 i=u1:=by
   rw [← hS_u1,← _w];congr 1
   apply ext_getElem (by simp;omega);intro i ab ag;simp [a4]
 have ai:r=m2+2 * b2+s+4 * h:=by
   have ak:=_aq ah a (fun i hi => heq1 i.val (by omega) hi)
   have a5 : ∑ i:Fin r,a ⟨i.val,by omega⟩=2 * r:=by
     have a6:(fun i:Fin r => a ⟨i.val,by omega⟩)=fun _ => 2:=by
       funext i;exact q ⟨i.val,by omega⟩ i.isLt
     rw [a6];simp;omega
   rw [a5,v] at ak;dsimp only [m2,u1,e,m] at hS_sum ⊢;omega
 let m1_path:=(r - 1) - m2
 have a7:2 * b2≤ m1_path:=by dsimp only [m1_path];omega
 let ws:Fin (r - 1)→ ℕ := fun j => if j.val % 2=0∧j.val < 2 * b2 then 1 else 0
 rcases _bX (r:=r) (b2:=b2) (by omega) with ⟨o,a8⟩
 let c0:Fin m→ ℕ := fun i => if i.val < 2 * b2 then 1 else if i.val < r then 2 else 1
 have a0 : ∑ i:Fin r,c0 ⟨i.val,by omega⟩=(1+2 * (2 * h)+s)+0+m1_path+2 * m2:=by
   have ac:ofFn (fun i:Fin r => c0 ⟨i.val,by omega⟩) =
       List.replicate (2 * b2) 1 ++ List.replicate (r - 2 * b2) 2:=by
     apply ext_getElem (by simp;omega)
     intro i ab ag;rw [getElem_ofFn];dsimp only [c0]
     have ad:i < r:=by simp at ab;exact ab
     by_cases hb:i < 2 * b2
     · rw [if_pos hb,List.getElem_append_left (by simp;omega),getElem_replicate]
     · rw [if_neg hb,if_pos ad,List.getElem_append_right (by simp;omega),getElem_replicate]
   rw [← _w,ac,List.sum_append,List.sum_replicate,List.sum_replicate];simp only [smul_eq_mul];dsimp only [m1_path];omega
 refine _b2 (f0:=1) (k0:=2 * h) (m2_ones:=0) (m1_ones:=m - r)
   (m1_path:=m1_path) (m2_path:=m2) (t0:=0)
   hh (le_refl 1) (by omega) hr1 ah (by omega) (by dsimp only [m1_path];omega)
   (fun _ => by dsimp only [m1_path];omega)
   c0 a3 a4 ws ?_ ?_ ?_ a0 (fun h => absurd h (Nat.lt_irrefl 0)) ?_
   (by rw [g];dsimp only [m1_path,m2,u1,e,m];omega)
   (by rw [o,b];dsimp only [m2,e];omega)
   (by rw [b];dsimp only [m1_path,m2,e,m];omega)
   (by rw [o];omega)
   (by rw [b,g];dsimp only [u1];omega)
   (by rw [o,b,g];dsimp only [m1_path,m2,u1,e,m];omega)
   ?_
 · intro i;dsimp only [c0]
   by_cases h1:i.val < 2 * b2
   · rw [if_pos h1]
   · by_cases h2:i.val < r
     · rw [if_neg h1,if_pos h2];omega
     · rw [if_neg h1,if_neg h2]
 · intro i hi;dsimp only [c0];rw [if_neg (by omega),if_neg (by omega)]
 · intro i _ ab ad;dsimp only [c0];rw [if_neg (by omega),if_pos ad]
 · intro i a1;right
   have ha1:a i=1 :=
     (w (S[i.val]'(by omega)) (List.getElem_mem (l:=S) (n:=i.val) (by omega))).2 a1
   by_contra hlt
   have ad:i.val < r:=by omega
   have ha2:=q i ad;omega
 · exact _bL hr1 (by omega) S hS_len hS_full q heq1 ws a8
private lemma _bw {d h f k s W b2 u : ℕ} {c:Multiset ℕ}
   (hh:1≤ h) (hf:3≤ f) (e : ∀ x ∈ c,1≤ x) (q:c≠ 0)
   (v:f+2 * k+s=d) (w:W+2 * b2+u=d) (a0:c.sum=d)
   (hrh:(1+k+s)+(1+b2+u)+c.card=d+2 - 2 * h)
   (g:b2≤ k) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z=c:=by
 have m:1≤ c.card:=by
   by_contra h0;exact q (Multiset.card_eq_zero.mp (by omega))
 have i:k+s+b2+u+c.card+2 * h=d:=by omega
 rcases Quotient.exists_rep c with ⟨n,p⟩;let a:=(n.map (fun x => (x - 1) / 2)).sum
 have b : ∀ L:List ℕ,(L:Multiset ℕ)=c →
     a=(L.map (fun x => (x - 1) / 2)).sum:=by
   intro L hL;have r:L.Perm n:=Quotient.exact (hL.trans p.symm);exact ((r.map _).sum_eq).symm
 by_cases a2:k - b2≤ 2 * h
 · exact _aU (f0:=2 * h+1 - (k - b2)) (k0:=k - b2) (u2:=0) (u1:=u)
     hh e v w a0 g i (by omega) (by omega) (by omega) (by omega)
     (fun _ _ => Nat.zero_le _)
 · by_cases a1:k - b2 - 2 * h≤ u∧k - b2 - 2 * h≤ a
   · exact _aU (f0:=1) (k0:=2 * h) (u2:=k - b2 - 2 * h)
       (u1:=u - (k - b2 - 2 * h)) hh e v w a0 g i
       (le_refl 1) (by omega) (by omega) (by omega)
       (fun L hL => by rw [← b L hL];exact a1.2)
   · push Not at a1
     by_cases t:u≤ a
     · have o:2 * h+u < k - b2:=by
         by_contra hle;exact absurd (a1 (by omega)) (by omega)
       exact _bC hh hf e v w a0 g i o
         (fun L hL => by rw [← b L hL];exact t)
     · have j:a < u:=by omega
       have l:a+2 * h < k - b2:=by
         by_contra hle
         by_cases a3:k - b2 - 2 * h≤ u
         · exact absurd (a1 a3) (by omega)
         · omega
       exact _bD hh e v w a0 g i
         a b l j
private lemma _cn {d h f k s W b2 u : ℕ} {c:Multiset ℕ}
   (hh:1≤ h) (hf:3≤ f) (hW:3≤ W) (a : ∀ x ∈ c,1≤ x) (b:c≠ 0)
   (g:f+2 * k+s=d) (i:W+2 * b2+u=d) (j:c.sum=d)
   (l:(1+k+s)+(1+b2+u)+c.card=d+2 - 2 * h) :
   ∃ x y z:Perm (Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
     fullCycleType y=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
     fullCycleType z=c:=by
 by_cases m:b2≤ k
 · exact _bw hh hf a b g i j l m
 · have e : ∃ x y z:Perm (Fin d),
       fullCycleType x=W::ₘ(Multiset.replicate b2 2+Multiset.replicate u 1) ∧
       fullCycleType y=f::ₘ(Multiset.replicate k 2+Multiset.replicate s 1) ∧
       fullCycleType z=c∧x * y * z=1∧Transitive x y z:=by
     rcases _bw hh hW a b i g j (by omega) (by omega) with
       ⟨x,y,z,h1,h2,h3,h4,h5⟩
     exact ⟨x,y,z,h3,h4,h5,h1,h2⟩
   rcases _aL (_at e) with ⟨x,y,z,h3,h4,h5,h1,h2⟩;exact ⟨x,y,z,h1,h2,h3,h4,h5⟩
private lemma _aX {m:Multiset ℕ}
   (d : ∀ x ∈ m,1≤ x) (h:(m.filter (3≤ ·)).card=0) :
   m=Multiset.replicate (m.count 2) 2+Multiset.replicate (m.count 1) 1:=by
 have a:m.filter (3≤ ·)=0:=Multiset.card_eq_zero.mp h
 ext x
 by_cases e:x=1
 · subst e;simp [count_add,count_replicate]
 · by_cases f:x=2
   · subst f;simp [count_add,count_replicate]
   · simp only [count_add,count_replicate,Ne.symm e,Ne.symm f,↓reduceIte,add_zero];apply count_eq_zero.mpr;intro g;have h1:=d x g
     have h3:3≤ x:=by omega
     have b:x ∈ m.filter (3≤ ·):=Multiset.mem_filter.mpr ⟨g,h3⟩
     rw [a] at b;exact Multiset.notMem_zero x b
private lemma _aM {m:Multiset ℕ}
   (h : ∀ x ∈ m,1≤ x) (l:(m.filter (3≤ ·)).card=1) :
   ∃ W,3≤ W∧m=W::ₘ(Multiset.replicate (m.count 2) 2+Multiset.replicate (m.count 1) 1):=by
 obtain ⟨W,hW_eq⟩:=Multiset.card_eq_one.mp l
 have g:W ∈ m.filter (3≤ ·):=by rw [hW_eq];simp
 obtain ⟨hWm,hW3⟩:=Multiset.mem_filter.mp g;have e:W::ₘm.erase W=m:=Multiset.cons_erase hWm
 have b:m.filter (3≤ ·)=W::ₘ(m.erase W).filter (3≤ ·):=by
   conv_lhs => rw [← e]
   exact Multiset.filter_cons_of_pos _ hW3
 have f:((m.erase W).filter (3≤ ·)).card=0:=by
   have k:(m.filter (3≤ ·)).card=((m.erase W).filter (3≤ ·)).card+1:=by
     rw [b,Multiset.card_cons]
   omega
 have d : ∀ x ∈ m.erase W,1≤ x:=fun x hx => h x (Multiset.mem_of_mem_erase hx);have a:=_aX d f
 have i:(2 : ℕ)≠ W:=by omega
 have j:(1 : ℕ)≠ W:=by omega
 rw [Multiset.count_erase_of_ne i,Multiset.count_erase_of_ne j] at a;refine ⟨W,hW3,?_⟩
 conv_lhs => rw [← e,a]
private lemma _aR {d : ℕ} {m:Multiset ℕ} (hd:1≤ d) (hm:Branch d m) :
   m.sum=d∧(∀ x ∈ m,1≤ x)∧m≠ 0:=by
 refine ⟨hm.2.1,fun x hx => hm.1 x hx,?_⟩;intro h0;have a:=hm.2.1;rw [h0,Multiset.sum_zero] at a;omega
private lemma _aS {d h : ℕ} {a b c:Multiset ℕ}
   (hh:1≤ h) (hd9:9≤ d) (hdeg:7+2 * h≤ d)
   (ha:Branch d a) (hb:Branch d b) (hc:Branch d c)
   (hrh:a.card+b.card+c.card+2 * h=d+2)
   (m:(a.filter (3≤ ·)).card=1)
   (hbr3:(b.filter (3≤ ·)).card≤ 1) :
   ∃ x y z:Equiv.Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have ⟨ha_sum,ha_pos,_⟩:=_aR (by omega:1≤ d) ha
 have ⟨hb_sum,hb_pos,_⟩:=_aR (by omega:1≤ d) hb
 have ⟨hc_sum,hc_pos,hc_ne⟩:=_aR (by omega:1≤ d) hc
 obtain ⟨f,hf3,ha_eq⟩:=_aM ha_pos m
 have i:f+2 * a.count 2+a.count 1=d:=by
   have h1:=ha_sum;rw [ha_eq,Multiset.sum_cons,Multiset.sum_add,sum_replicate,sum_replicate] at h1;simp only [smul_eq_mul,mul_one] at h1;omega
 have k:a.card=1+a.count 2+a.count 1:=by
   conv_lhs => rw [ha_eq]
   simp [Multiset.card_cons,Multiset.card_add,card_replicate];omega
 by_cases o:(b.filter (3≤ ·)).card=0
 · have g:=_aX hb_pos o
   have e:2 * b.count 2+b.count 1=d:=by
     have h1:=hb_sum;rw [g,Multiset.sum_add,sum_replicate,sum_replicate] at h1;simp only [smul_eq_mul,mul_one] at h1;omega
   have j:b.card=b.count 2+b.count 1:=by
     conv_lhs => rw [g]
     simp [Multiset.card_add,card_replicate]
   have l:(1+a.count 2+a.count 1)+(b.count 2+b.count 1)+c.card=d+2 - 2 * h:=by
     omega
   obtain ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩ :=
     _ca hh (by omega:2≤ f) hc_pos hc_ne i e hc_sum l
   exact ⟨x,y,z,hfx.trans ha_eq.symm,hfy.trans g.symm,hfz,hxyz,htr⟩
 · have n:(b.filter (3≤ ·)).card=1:=by omega
   obtain ⟨W,hW3,g⟩:=_aM hb_pos n
   have e:W+2 * b.count 2+b.count 1=d:=by
     have h1:=hb_sum;rw [g,Multiset.sum_cons,Multiset.sum_add,sum_replicate,sum_replicate] at h1;simp only [smul_eq_mul,mul_one] at h1;omega
   have j:b.card=1+b.count 2+b.count 1:=by
     conv_lhs => rw [g]
     simp [Multiset.card_cons,Multiset.card_add,card_replicate];omega
   have l:(1+a.count 2+a.count 1)+(1+b.count 2+b.count 1)+c.card=d+2 - 2 * h:=by
     omega
   obtain ⟨x,y,z,hxyz,htr,hfx,hfy,hfz⟩ :=
     _cn hh hf3 hW3 hc_pos hc_ne i e hc_sum l
   exact ⟨x,y,z,hfx.trans ha_eq.symm,hfy.trans g.symm,hfz,hxyz,htr⟩
def H1 : Prop :=
∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
  Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
  3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
  ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
  ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
  (a.filter (3≤ ·)).card=1 →
  2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card→ h=1→ (2 ∈ b∨2 ∈ c) →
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
  2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card→ h=1→ 2 ∉ b→ 2 ∉ c →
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
def H3 : Prop :=
∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
  Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
  3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
  ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
  ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
  (a.filter (3≤ ·)).card=1 →
  2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card→ 2≤ h →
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
   H1→ H2→ H3 →
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2:=by
 intro hh1 hh2 hh3 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hndt
 by_cases hbr:(b.filter (3≤ ·)).card≤ 1
 · exact _aS hh hd9 hdeg ha hb hc hrh har3 hbr
 · by_cases hcr:(c.filter (3≤ ·)).card≤ 1
   · exact _aL (_aS hh hd9 hdeg ha hc hb (by omega) har3 hcr)
   · have hbr2:2≤ (b.filter (3≤ ·)).card:=by omega
     have hcr2:2≤ (c.filter (3≤ ·)).card:=by omega
     by_cases hh2_case:2≤ h
     · exact hh3 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr2 hcr2 hh2_case hndt
     · have hh1_eq:h=1:=by omega
       by_cases h2bc:2 ∈ b∨2 ∈ c
       · exact hh1 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr2 hcr2 hh1_eq h2bc hndt
       · have h2nb:2 ∉ b:=fun hmem => h2bc (Or.inl hmem);have h2nc:2 ∉ c:=fun hmem => h2bc (Or.inr hmem);exact hh2 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr2 hcr2 hh1_eq h2nb h2nc hndt
end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
